---- MODULE SchurCliffordStateMachine ----
(* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 * TLA+ design model (SchurCliffordStateMachine.tla, checked via TLC) of the
 * Five-Pillar Schur-Clifford Verification Pipeline (Build Standard B23).
 *)
EXTENDS Naturals, Sequences

CONSTANTS Pillars, Engines

VARIABLES
  leanBuilt,
  axiomsClean,
  digestsMatched,
  stage

Init ==
  /\ leanBuilt = FALSE
  /\ axiomsClean = FALSE
  /\ digestsMatched = FALSE
  /\ stage = "init"

BuildLean ==
  /\ stage = "init"
  /\ leanBuilt' = TRUE
  /\ stage' = "lean_built"
  /\ UNCHANGED <<axiomsClean, digestsMatched>>

AuditAxioms ==
  /\ stage = "lean_built"
  /\ leanBuilt = TRUE
  /\ axiomsClean' = TRUE
  /\ stage' = "axioms_audited"
  /\ UNCHANGED <<leanBuilt, digestsMatched>>

VerifyDigests ==
  /\ stage = "axioms_audited"
  /\ axiomsClean = TRUE
  /\ digestsMatched' = TRUE
  /\ stage' = "certified"
  /\ UNCHANGED <<leanBuilt, axiomsClean>>

Next == BuildLean \/ AuditAxioms \/ VerifyDigests

TypeInvariant ==
  /\ leanBuilt \in BOOLEAN
  /\ axiomsClean \in BOOLEAN
  /\ digestsMatched \in BOOLEAN
  /\ stage \in {"init", "lean_built", "axioms_audited", "certified"}

SafetyInvariant ==
  (stage = "certified") => (leanBuilt /\ axiomsClean /\ digestsMatched)

Spec == Init /\ [][Next]_<<leanBuilt, axiomsClean, digestsMatched, stage>>
====
