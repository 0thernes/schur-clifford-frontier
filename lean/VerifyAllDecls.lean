module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Lean
public import SchurClifford
public import PalomarSolution

/-!
# Exhaustive Environment Axiom Sweep (`lean/VerifyAllDecls.lean`)

Uses `Lean.collectAxioms` to inspect **every** declaration under `SchurClifford.*`
in the compiled environment, failing compilation if ANY declaration depends on
an axiom outside `{propext, Classical.choice, Quot.sound}`.
-/

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut violations : Array String := #[]
  for (name, _) in env.constants.map₁.toList do
    if name.getRoot == `SchurClifford then
      let axioms ← collectAxioms name
      checked := checked + 1
      for ax in axioms do
        if !allowed.contains ax then
          violations := violations.push s!"{name} uses forbidden axiom {ax}"
  if !violations.isEmpty then
    throwError s!"AXIOM SWEEP FAILED ({violations.size} violations):\n{String.intercalate "\n" violations.toList}"
  IO.println s!"EXHAUSTIVE AXIOM SWEEP PASSED: {checked} SchurClifford.* declarations strictly within [propext, Classical.choice, Quot.sound]."
