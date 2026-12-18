import Theorem1
import Proposition3
import Lean.Util.CollectAxioms

/-! Check the public results, then every declaration in the local proof modules. -/

#print axioms Gutzwiller.canonical
#print axioms Gutzwiller.Theorem1.part_a
#print axioms Gutzwiller.Spectral.domain_iff
#print axioms Gutzwiller.Theorem1.linear_energy
#print axioms Gutzwiller.linear_response
#print axioms Gutzwiller.Convexity.response_limit
#print axioms Gutzwiller.Theorem1.part_b
#print axioms Gutzwiller.Theorem1.part_c
#print axioms Gutzwiller.Theorem1.part_d
#print axioms Gutzwiller.Theorem1.part_e
#print axioms Gutzwiller.Theorem1.part_e_transverse

#print axioms Gutzwiller.Coherent.state_apply
#print axioms Gutzwiller.Proposition3.part_a
#print axioms Gutzwiller.Proposition3.part_b
#print axioms Gutzwiller.Proposition3.part_b_ray
#print axioms Gutzwiller.Proposition3.part_c
#print axioms Gutzwiller.Proposition3.part_d

/- The two root modules must reach every proof file, including private lemmas.
   Resolve names from paths and share the kernel traversal used by #print axioms. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut todo : List Name := []
  let mut modules := 0
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let mut dirs : List (System.FilePath × Name) := [(dir, .anonymous)]
  repeat
    let (folder, ns) :: rest := dirs | break
    dirs := rest
    for file in ← folder.readDir do
      if file.fileName == ".lake" || file.fileName == ".git" then continue
      if ← file.path.isDir then
        dirs := (file.path, Name.str ns file.fileName) :: dirs
        continue
      if file.path.extension != some "lean" then continue
      if ns == .anonymous && file.fileName == "Audit.lean" then continue
      let some stem := file.path.fileStem | throwError "Missing module name"
      let name := Name.str ns stem
      let some i := env.header.moduleNames.idxOf? name | throwError "Missing import {name}"
      modules := modules + 1
      for ci in env.header.moduleData[i]!.constants do
        todo := ci.name :: todo
  if modules == 0 then throwError "No proof modules found"
  let check : CollectAxioms.M Unit := todo.forM CollectAxioms.collect
  let (_, result) := (check.run env).run {}
  for n in result.axioms do
    unless allowed.contains n do throwError "Unapproved assumption {n}"
  logInfo m!"Verified {todo.length} declarations in {modules} modules. Axioms used {result.axioms}."
