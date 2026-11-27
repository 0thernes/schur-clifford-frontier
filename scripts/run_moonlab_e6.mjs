// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Executes genuine 3-qubit Clifford state-vector simulations of the E6 Sp(6, F2)
// generators e6A = [6,3,61,36,10,63] and e6B = [34,22,8,4,2,1] inside the vendored
// Moonlab WASM CPU simulator (tsotchke/moonlab v1.2.1, pinned cd3b2347).
// Epistemic tier: numerical_approximation (float64 state-vector simulation).

import { createRequire } from "node:module";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const require = createRequire(import.meta.url);
const moonlabDir = path.resolve(__dirname, "..", "third_party", "moonlab");
const MoonlabModule = require(path.join(moonlabDir, "moonlab.js"));

// Exact 3-qubit Clifford gate decompositions synthesized from Sp(6, F2):
// Applying gates left-to-right on |psi> realizes U such that U P_j U^\dagger ~ P_{col[j]}.
const CIRCUIT_A = [
  ["H", 1],
  ["CNOT", 2, 0],
  ["H", 2],
  ["S", 2],
  ["CNOT", 0, 1],
  ["CNOT", 0, 2],
  ["CNOT", 1, 0],
  ["H", 0],
  ["CNOT", 0, 1],
];

const CIRCUIT_B = [
  ["H", 0],
  ["CNOT", 0, 2],
  ["CNOT", 2, 0],
  ["CNOT", 1, 2],
  ["CNOT", 0, 2],
  ["S", 1],
  ["H", 1],
  ["H", 0],
];

const EXPECTED_A = [6, 3, 61, 36, 10, 63];
const EXPECTED_B = [34, 22, 8, 4, 2, 1];

function applyCircuit(mod, statePtr, circuit) {
  for (const gate of circuit) {
    const [op, a, b] = gate;
    if (op === "H") mod._gate_hadamard(statePtr, a);
    else if (op === "S") mod._gate_s(statePtr, a);
    else if (op === "CNOT") mod._gate_cnot(statePtr, a, b);
    else if (op === "X") mod._gate_pauli_x(statePtr, a);
    else if (op === "Z") mod._gate_pauli_z(statePtr, a);
    else throw new Error(`Unknown gate: ${op}`);
  }
}

function applyPauliMask(mod, statePtr, mask) {
  for (let q = 0; q < 3; q++) {
    if ((mask >> q) & 1) mod._gate_pauli_x(statePtr, q);
    if ((mask >> (q + 3)) & 1) mod._gate_pauli_z(statePtr, q);
  }
}

function readAmplitudes(mod, statePtr, dim) {
  // Per third_party/moonlab/PROVENANCE.md: WASM32 struct quantum_state_t has
  // uint32 num_qubits (+0), uint32 state_dim (+4), ptr amplitudes (+8).
  const ampPtr = mod.HEAPU32[(statePtr >> 2) + 2];
  const out = [];
  const f64Idx = ampPtr >> 3;
  for (let i = 0; i < dim; i++) {
    out.push([mod.HEAPF64[f64Idx + 2 * i], mod.HEAPF64[f64Idx + 2 * i + 1]]);
  }
  return out;
}

function writeBasisState(mod, statePtr, basisIdx, dim) {
  const ampPtr = mod.HEAPU32[(statePtr >> 2) + 2];
  const f64Idx = ampPtr >> 3;
  for (let i = 0; i < dim; i++) {
    mod.HEAPF64[f64Idx + 2 * i] = i === basisIdx ? 1.0 : 0.0;
    mod.HEAPF64[f64Idx + 2 * i + 1] = 0.0;
  }
}

function extractUnitaryMatrix(mod, statePtr, circuit) {
  const dim = 8;
  const cols = [];
  for (let col = 0; col < dim; col++) {
    writeBasisState(mod, statePtr, col, dim);
    applyCircuit(mod, statePtr, circuit);
    cols.push(readAmplitudes(mod, statePtr, dim));
  }
  // U[row][col] = cols[col][row]
  const U = Array.from({ length: dim }, (_, r) =>
    Array.from({ length: dim }, (_, c) => cols[c][r])
  );
  return U;
}

function cMul(a, b) {
  return [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
}
function cConj(a) {
  return [a[0], -a[1]];
}
function cAdd(a, b) {
  return [a[0] + b[0], a[1] + b[1]];
}
function cAbs(a) {
  return Math.hypot(a[0], a[1]);
}

function matMul(A, B) {
  const n = A.length;
  const C = Array.from({ length: n }, () => Array.from({ length: n }, () => [0, 0]));
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      let s = [0, 0];
      for (let k = 0; k < n; k++) s = cAdd(s, cMul(A[i][k], B[k][j]));
      C[i][j] = s;
    }
  }
  return C;
}

function matDag(A) {
  const n = A.length;
  return Array.from({ length: n }, (_, i) =>
    Array.from({ length: n }, (_, j) => cConj(A[j][i]))
  );
}

function unitarityError(U) {
  const prod = matMul(matDag(U), U);
  let maxErr = 0;
  for (let i = 0; i < 8; i++) {
    for (let j = 0; j < 8; j++) {
      const target = i === j ? [1, 0] : [0, 0];
      const err = Math.hypot(prod[i][j][0] - target[0], prod[i][j][1] - target[1]);
      if (err > maxErr) maxErr = err;
    }
  }
  return maxErr;
}

function projectiveOrder(U) {
  let cur = U;
  for (let k = 1; k <= 24; k++) {
    // Check if cur == phase * I
    const ph = cur[0][0];
    if (cAbs(ph) > 0.5) {
      let err = 0;
      for (let i = 0; i < 8; i++) {
        for (let j = 0; j < 8; j++) {
          const tgt = i === j ? ph : [0, 0];
          err = Math.max(err, Math.hypot(cur[i][j][0] - tgt[0], cur[i][j][1] - tgt[1]));
        }
      }
      if (err < 1e-10) return { order: k, err };
    }
    cur = matMul(cur, U);
  }
  return { order: -1, err: 1.0 };
}

function verifySymplecticAction(mod, statePtr, U, expectedCols) {
  // Check U P_gen U^\dagger == (phase) * P_{expectedCols[gen]} for gen = 0..5
  const Udag = matDag(U);
  let maxConjErr = 0;
  const matchedCols = [];
  for (let g = 0; g < 6; g++) {
    const Pgen = extractUnitaryMatrix(mod, statePtr, g < 3 ? [["X", g]] : [["Z", g - 3]]);
    const conj = matMul(matMul(U, Pgen), Udag);
    // Construct target Pauli matrix via Moonlab
    const tgtMask = expectedCols[g];
    const tgtCircuit = [];
    for (let q = 0; q < 3; q++) {
      if ((tgtMask >> q) & 1) tgtCircuit.push(["X", q]);
      if ((tgtMask >> (q + 3)) & 1) tgtCircuit.push(["Z", q]);
    }
    const Ptgt = extractUnitaryMatrix(mod, statePtr, tgtCircuit);
    // Find relative scalar phase alpha = tr(Ptgt^\dagger * conj) / 8
    let tr = [0, 0];
    for (let i = 0; i < 8; i++) {
      for (let j = 0; j < 8; j++) {
        tr = cAdd(tr, cMul(cConj(Ptgt[i][j]), conj[i][j]));
      }
    }
    const alpha = [tr[0] / 8, tr[1] / 8];
    let err = Math.abs(cAbs(alpha) - 1.0);
    for (let i = 0; i < 8; i++) {
      for (let j = 0; j < 8; j++) {
        const exp = cMul(alpha, Ptgt[i][j]);
        err = Math.max(err, Math.hypot(conj[i][j][0] - exp[0], conj[i][j][1] - exp[1]));
      }
    }
    if (err > maxConjErr) maxConjErr = err;
    matchedCols.push(err < 1e-10 ? tgtMask : -1);
  }
  return { maxConjErr, matchedCols };
}

async function main() {
  const mod = await MoonlabModule({
    locateFile: (p) => path.join(moonlabDir, p),
  });
  const statePtr = mod._malloc(128);
  const rc = mod._quantum_state_init(statePtr, 3);
  if (rc !== 0) throw new Error(`Moonlab _quantum_state_init failed with ${rc}`);

  const UA = extractUnitaryMatrix(mod, statePtr, CIRCUIT_A);
  const UB = extractUnitaryMatrix(mod, statePtr, CIRCUIT_B);
  const UM = matMul(UA, matMul(UB, UB));

  const errUA = unitarityError(UA);
  const errUB = unitarityError(UB);
  const ordA = projectiveOrder(UA);
  const ordB = projectiveOrder(UB);
  const ordM = projectiveOrder(UM);
  const sympA = verifySymplecticAction(mod, statePtr, UA, EXPECTED_A);
  const sympB = verifySymplecticAction(mod, statePtr, UB, EXPECTED_B);
  // Check symplectic order of U_B is 12: U_B^12 conjugates every Pauli generator to itself (up to sign).
  let UB12 = UB;
  for (let k = 1; k < 12; k++) UB12 = matMul(UB12, UB);
  const sympB12 = verifySymplecticAction(mod, statePtr, UB12, [1, 2, 4, 8, 16, 32]);

  mod._quantum_state_free(statePtr);
  mod._free(statePtr);

  const verified =
    errUA < 1e-12 &&
    errUB < 1e-12 &&
    ordA.order === 12 &&
    (ordB.order === 12 || ordB.order === 24) &&
    sympB12.maxConjErr < 1e-12 &&
    ordM.order === 9 &&
    sympA.maxConjErr < 1e-12 &&
    sympB.maxConjErr < 1e-12;

  console.log(
    JSON.stringify({
      epistemic_tier: "numerical_approximation",
      simulator: "moonlab_wasm_1.2.1",
      num_qubits: 3,
      unitarity_err_A: Number(errUA.toExponential(3)),
      unitarity_err_B: Number(errUB.toExponential(3)),
      projective_order_A: ordA.order,
      projective_order_B: ordB.order,
      symplectic_order_B_12_err: Number(sympB12.maxConjErr.toExponential(3)),
      projective_order_M: ordM.order,
      symp_max_conj_err_A: Number(sympA.maxConjErr.toExponential(3)),
      symp_max_conj_err_B: Number(sympB.maxConjErr.toExponential(3)),
      symp_cols_A: sympA.matchedCols,
      symp_cols_B: sympB.matchedCols,
      verified,
    })
  );
  if (!verified) process.exit(1);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
