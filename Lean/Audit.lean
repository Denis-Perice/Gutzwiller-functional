import SmoothEnergy
import Spectral

/-! Audit the statements in the order of Theorem 1 and Proposition 2. -/

#print axioms Gutzwiller.canonical
#print axioms Gutzwiller.phase_orbit
#print axioms Gutzwiller.Spectral.domain_iff
#print axioms Gutzwiller.Spectral.eigen_iff
#print axioms Gutzwiller.Spectral.ground_eq
#print axioms Gutzwiller.convexity
#print axioms Gutzwiller.linear_response
#print axioms Gutzwiller.scalar_identities
#print axioms Gutzwiller.self_consistency
#print axioms Gutzwiller.insulating_states
#print axioms Gutzwiller.superfluid_state
#print axioms Gutzwiller.conclusions
#print axioms Gutzwiller.monotone_iteration
#print axioms Gutzwiller.SmoothEnergy.critical_exponent
#print axioms Gutzwiller.SmoothEnergy.transverse_exponent

#print axioms Gutzwiller.Coherent.state_apply
#print axioms Gutzwiller.CoherentLimit.coherent_limit
#print axioms Gutzwiller.mott_limit
#print axioms Gutzwiller.atomic_ray_limit
#print axioms Gutzwiller.Low.low_density_limits
#print axioms Gutzwiller.High.high_density

/- Check every declaration in the proof modules, including private lemmas.
   Traverse the dependency graph once, sharing work between the proofs. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut todo : List Name := []
  let mut modules := 0
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  for file in ← dir.readDir do
    if file.path.extension != some "lean" || file.fileName == "Audit.lean" then continue
    let some stem := file.path.fileStem | throwError "Missing module name"
    let name := Name.mkSimple stem
    let some i := env.header.moduleNames.idxOf? name | throwError "Missing import {name}"
    modules := modules + 1
    for ci in env.header.moduleData[i]!.constants do
      todo := ci.name :: todo
  if modules == 0 then throwError "No proof modules found"
  let count := todo.length
  let mut visited : NameHashSet := {}
  let mut used : NameSet := {}
  repeat
    let n :: rest := todo | break
    todo := rest
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | throwError "Unknown declaration {n}"
    if let .axiomInfo _ := ci then
      unless allowed.contains n do throwError "Unapproved assumption {n}"
      used := used.insert n
    for dep in ci.getUsedConstantsAsSet do
      unless visited.contains dep do todo := dep :: todo
  logInfo m!"Verified {count} declarations in {modules} modules. Axioms used {used.toList}."
