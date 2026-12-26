import CoverageSplit

/-!
# A source dependency report for the infinite-return proof

Run from the restored project. The output is an adjacency list. The two
edge lists on each row are dependencies of the type and of the body.
The traversal stops at standard library modules.
-/

open Lean Elab Command
set_option maxHeartbeats 0
namespace AreaAudit

def baseline (m : Name) : Bool :=
  [`Mathlib, `Init, `Lean, `Std, `Batteries, `Aesop, `Qq,
   `Plausible, `ProofWidgets, `Cli, `ImportGraph].contains m.getRoot

structure Visits where
  keys : Std.HashMap Name (Option Nat) := {}
  next : Nat := 0

def bodyNames (v : ConstantInfo) : String × Array Name :=
  match v with
  | .defnInfo d => ("def", d.value.getUsedConstants)
  | .thmInfo d => ("thm", d.value.getUsedConstants)
  | .opaqueInfo d => ("opaque", d.value.getUsedConstants)
  | .inductInfo d => ("inductive", d.ctors.toArray)
  | _ => ("other", #[])

partial def record (h : IO.FS.Handle) (ms : Array Name) (c : Name) :
    StateT Visits CommandElabM (Option Nat) := do
  if let some x := (← get).keys[c]? then return x
  let env ← getEnv
  let some ix := env.getModuleIdxFor? c | throwError "Missing module for {c}"
  let m := ms[ix.toNat]!
  if baseline m then
    modify fun v => {v with keys := v.keys.insert c none}
    return none
  let i := (← get).next
  modify fun v => {keys := v.keys.insert c (some i), next := i+1}
  let some v := env.checked.get.find? c | throwError "Missing declaration {c}"
  let (kind, xs) := bodyNames v
  let t ← v.type.getUsedConstants.filterMapM (record h ms)
  let b ← xs.filterMapM (record h ms)
  let (s, e) ← if let some a ← findDeclarationRanges? c then
    pure (a.range.pos.line, a.range.endPos.line)
    else pure (0, 0)
  let row := Json.arr #[toJson i, toJson m.toString, toJson c.toString,
    toJson kind, toJson s, toJson e, toJson t, toJson b]
  h.putStrLn row.compress
  return some i

run_cmd do
  let file : System.FilePath := "proof-dependencies.jsonl"
  if ← file.pathExists then throwError "Output already exists at {file}"
  let env ← getEnv
  let h ← IO.FS.Handle.mk file .writeNew
  let (_, visited) ← (record h env.header.moduleNames ``ScienceJournal.coverage).run {}
  let (_, v) ← (record h env.header.moduleNames ``ScienceJournal.infinite_returns_null).run visited
  let _ ← (record h env.header.moduleNames ``CoverageSplit.assembled).run v
  h.flush

end AreaAudit
