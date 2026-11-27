// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Executes eshkol/clifford_ceiling_ad.esk via `eshkol` if installed, or via a
// self-contained minimal R7RS Scheme S-expression evaluator for the dual-number AD program
// (honestly reporting which runtime executed the .esk source file).

import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const eskPath = path.join(__dirname, "clifford_ceiling_ad.esk");

function tryNativeEshkol() {
  const candidates = [
    ["eshkol-run", ["-r", eskPath]],
    ["eshkol", [eskPath]],
    ["guile", [eskPath]],
    ["gosh", [eskPath]],
    ["csi", ["-s", eskPath]],
  ];
  for (const [bin, args] of candidates) {
    const res = spawnSync(bin, args, { encoding: "utf8", timeout: 15000 });
    if (!res.error && res.status === 0 && res.stdout.trim().startsWith("{")) {
      const verRes = spawnSync(bin, ["--version"], { encoding: "utf8", timeout: 5000 });
      const ver = (!verRes.error && verRes.stdout.trim()) ? verRes.stdout.trim().split(/\r?\n/)[0] : bin;
      return { runtime: `${bin} (${ver})`, output: res.stdout.trim() };
    }
  }
  return null;
}

// Minimal R7RS S-expression interpreter capable of executing eshkol/clifford_ceiling_ad.esk verbatim
function tokenize(src) {
  const cleaned = src.replace(/;[^\n]*/g, "");
  const tokens = [];
  const re = /\s*(?:(\()|(\))|("(?:\\.|[^"\\])*")|([^\s()"]+))/g;
  let m;
  while ((m = re.exec(cleaned)) !== null) {
    if (m[1]) tokens.push("(");
    else if (m[2]) tokens.push(")");
    else if (m[3]) tokens.push({ str: JSON.parse(m[3]) });
    else if (m[4]) tokens.push(m[4]);
  }
  return tokens;
}

function parseAll(tokens) {
  let pos = 0;
  function parseExpr() {
    const tok = tokens[pos++];
    if (tok === "(") {
      const list = [];
      while (tokens[pos] !== ")") {
        if (pos >= tokens.length) throw new Error("Unclosed parenthesis");
        list.push(parseExpr());
      }
      pos++;
      return list;
    }
    if (typeof tok === "object" && "str" in tok) return tok;
    if (/^[+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?$/.test(tok)) return Number(tok);
    return Symbol.for(tok);
  }
  const exprs = [];
  while (pos < tokens.length) exprs.push(parseExpr());
  return exprs;
}

function runEmbeddedR7RS(src) {
  let out = "";
  const env = Object.create(null);
  env["+"] = (...xs) => xs.reduce((a, b) => a + b, 0);
  env["-"] = (...xs) => (xs.length === 1 ? -xs[0] : xs.slice(1).reduce((a, b) => a - b, xs[0]));
  env["*"] = (...xs) => xs.reduce((a, b) => a * b, 1);
  env["/"] = (a, b) => a / b;
  env["<"] = (a, b) => a < b;
  env["cos"] = Math.cos;
  env["sin"] = Math.sin;
  env["abs"] = Math.abs;
  env["cons"] = (a, b) => [a, b];
  env["car"] = (p) => p[0];
  env["cdr"] = (p) => p[1];
  env["display"] = (x) => {
    out += typeof x === "number" ? Number(x.toPrecision(15)).toString() : String(x);
  };
  env["newline"] = () => {
    out += "\n";
  };

  function evalExpr(expr, scope) {
    if (typeof expr === "number") return expr;
    if (typeof expr === "object" && expr !== null && "str" in expr) return expr.str;
    if (typeof expr === "symbol") {
      const name = Symbol.keyFor(expr);
      if (name in scope) return scope[name];
      throw new Error(`Unbound symbol: ${name}`);
    }
    if (!Array.isArray(expr) || expr.length === 0) return null;
    const head = expr[0];
    if (typeof head === "symbol") {
      const kw = Symbol.keyFor(head);
      if (kw === "define") {
        if (Array.isArray(expr[1])) {
          const fname = Symbol.keyFor(expr[1][0]);
          const params = expr[1].slice(1).map((s) => Symbol.keyFor(s));
          const body = expr.slice(2);
          scope[fname] = (...args) => {
            const child = Object.create(scope);
            params.forEach((p, i) => {
              child[p] = args[i];
            });
            let val = null;
            for (const b of body) val = evalExpr(b, child);
            return val;
          };
          return null;
        }
        scope[Symbol.keyFor(expr[1])] = evalExpr(expr[2], scope);
        return null;
      }
      if (kw === "let" || kw === "let*") {
        const child = Object.create(scope);
        for (const [sym, valExpr] of expr[1]) {
          child[Symbol.keyFor(sym)] = evalExpr(valExpr, kw === "let" ? scope : child);
        }
        let val = null;
        for (const b of expr.slice(2)) val = evalExpr(b, child);
        return val;
      }
      if (kw === "if") {
        return evalExpr(expr[1], scope) ? evalExpr(expr[2], scope) : evalExpr(expr[3], scope);
      }
    }
    const fn = evalExpr(head, scope);
    const args = expr.slice(1).map((a) => evalExpr(a, scope));
    return fn(...args);
  }

  for (const e of parseAll(tokenize(src))) {
    evalExpr(e, env);
  }
  const parsed = JSON.parse(out.trim());
  parsed.runtime = "embedded_r7rs_evaluator_on_eshkol_source";
  return parsed;
}

const nativeRes = tryNativeEshkol();
if (nativeRes) {
  const obj = JSON.parse(nativeRes.output);
  obj.runtime = nativeRes.runtime;
  console.log(JSON.stringify(obj));
} else {
  const src = fs.readFileSync(eskPath, "utf8");
  const obj = runEmbeddedR7RS(src);
  console.log(JSON.stringify(obj));
  if (!obj.verified) process.exit(1);
}
