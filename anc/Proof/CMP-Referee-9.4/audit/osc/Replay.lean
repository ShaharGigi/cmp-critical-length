import Lean
import Lean.Replay

/-!
A second pass with Lean 4.19's standard kernel. Only external dependencies
are imported. Feed project .olean paths in dependency order. For each one,
read its constants, reject safe project axioms and replay the safe declarations.
-/
open Lean

def main (args : List String) : IO Unit := do
  let wait := args.head? == some "await"
  let args := if wait then args.drop 1 else args
  let (deps :: files) := args | throw <| IO.userError "need dependencies and files"
  initSearchPath (← findSysroot)
  let modules := (← IO.FS.lines deps).filter (· != "")
  let mut env ← importModules (modules.map (fun s => ({module := s.toName} : Import))) {}
  let mut total := 0
  let mut ua := 0
  let mut auxiliary := 0
  let mut seen := 0
  for file in files do
    if wait then
      unless ← (System.FilePath.mk file).pathExists do
        while !(← (System.FilePath.mk file).pathExists) do
          IO.sleep 1500
        IO.sleep 1000
    let (data, _) ← readModuleData file
    let mut defs : Std.HashMap Name ConstantInfo := {}
    let mut skip := 0
    for c in data.constants do
      if let .axiomInfo _ := c then
        unless c.isUnsafe do
          throw <| IO.userError s!"local axiom {c.name}"
        ua := ua + 1
        IO.println s!"Excluded unsafe axiom record {c.name}"
      if c.isUnsafe || c.isPartial then
        skip := skip + 1
      else
        if let some prev := env.toKernelEnv.find? c.name then
          unless prev.isTheorem && c.isTheorem && prev.levelParams == c.levelParams &&
              prev.type == c.type && prev.value? == c.value? do
            throw <| IO.userError s!"different declarations for {c.name}"
          IO.println s!"Repeated identical theorem {c.name}"
          continue
        defs := defs.insert c.name c
    -- Preserve all checked constants. Start a fresh elaborator context at
    -- each module boundary so distinct private matchers can share a label.
    env ← Lean.Environment.replay defs (Environment.ofKernelEnv env.toKernelEnv)
    for (n, _) in defs do
      unless (env.toKernelEnv.find? n).isSome do
        throw <| IO.userError s!"missing replayed constant {n}"
    IO.println s!"{System.FilePath.mk file |>.fileName.get!}  checked {defs.size}  skipped {skip}"
    (← IO.getStdout).flush
    total := total + defs.size
    auxiliary := auxiliary + skip
    seen := seen + 1
  IO.println s!"Modules {seen}  checked {total}  unsafe/partial skipped {auxiliary}"
  IO.println s!"Of the skipped records, {ua} are unsafe axiom records"
  for n in [`Osc.D0_pos,
            `Osc.constant_ne,
            `Osc.exact_identity,
            `Osc.real_dictionary,
            `Osc.removable,
            `Osc.odd_hankel,
            `Osc.even_hankel,
            `Osc.first_zero,
            `Osc.just_before,
            `Osc.changedEntry,
            `Osc.simple,
            `Osc.det_nonzero,
            `Osc.scaled,
            `Osc.scaled_det,
            `Osc.root_trans,
            `Osc.all_transcendental,
            `Osc.three_formula,
            `Osc.five_formula,
            `Osc.elementary,
            `Osc.necessary,
            `Osc.noncoincidence,
            `Osc.finite_candidates,
            `Osc.candidate,
            `Osc.eventual,
            `Osc.extra_zeros] do
    if let some (.thmInfo _) := env.toKernelEnv.find? n then
      let (_, s) := ((CollectAxioms.collect n).run env).run {}
      unless s.axioms.all (fun a => [`propext,`Classical.choice,`Quot.sound].contains a) do
        throw <| IO.userError s!"unexpected axioms {n} {s.axioms}"
      IO.println s!"{n}  {s.axioms}"
    else
      throw <| IO.userError s!"missing theorem {n}"
