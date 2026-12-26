/-
Copyright (c) 2026 Trần Kim Hương, Nguyễn Xuân Thảo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trần Kim Hương, Nguyễn Xuân Thảo
-/
import QMellin
import Lean.Util.CollectAxioms

/-!
# Axiom audit

The build of this file fails if any declaration in the namespace `QMellin` depends on an axiom other
than `propext`, `Classical.choice` and `Quot.sound`. In particular it fails if a proof contains
`sorry`.
-/

open Lean Elab Command

run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in (← getEnv).constants.map₁.toList do
    if (`QMellin).isPrefixOf name && !name.isInternal then
      let bad := (← liftCoreM (collectAxioms name)).toList.filter (· ∉ allowed)
      unless bad.isEmpty do
        throwError "{name} depends on the axioms {bad}"
      count := count + 1
  if count < 400 then
    throwError "only {count} declarations were found; the audit is incomplete"
