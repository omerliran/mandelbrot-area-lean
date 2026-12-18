import Lean
import Comparison

open Lean Elab Command

set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let trusted := [`propext, `Quot.sound, `Classical.choice]
  let mut count : Nat := 0
  let mut printed : Nat := 0
  let mut found : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    if (`Comparison).isPrefixOf mod.module then
      found := found + 1
      for ci in data.constants do
        let n := ci.name
        let axs ← collectAxioms n
        for ax in axs do
          unless trusted.contains ax do throwError "{n} uses {ax}"
        count := count + 1
        if ci.isTheorem && !n.isInternal && !isPrivateName n then
          elabCommand (← `(command| #print axioms $(mkIdent n)))
          printed := printed + 1
  unless found == 1 do throwError "Expected 1 project modules, checked {found}"
  logInfo m!"Checked {count} declarations and printed {printed} theorem dependencies in {found} Comparison modules"
