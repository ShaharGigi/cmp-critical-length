from pathlib import Path
p=Path("Standalone")
s=(p/'RootTable.lean').read_text()
s=s[:s.index("set_option maxHeartbeats")]+s[s.index("def grid"):s.index("def rowsOK")]+s[s.index("def runs"):s.index("theorem from_runs")]+'end CMP8\nopen CMP8\n'
s+='''
namespace TwoStep
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
def lower (a i : Nat) : Nat :=
  let e := min a 7
  lo a + (if i = 0 then 0 else 31100+700*e) +
    (if i < 2 then 0 else 31100+440*e) + 31415*(i-2)
'''
i=(p/'IntervalTest.lean').read_text()
s+=i[i.index('def g :='):i.index('def gridOK')]
s+=i[i.index('def gap '):i.index('def block ')]
s+='''
def score (a b p : Nat) :=
  let X := hi (a+b)
  let Y := lo (a+b)
  let c := w a X p (Audit.l b)
  massCap X Y (lo a) c * addUp (fun i => (column a b X Y p i).cap ^ 2) (p+1)

def firstTwo (a : Nat) := stepOK a 0 && stepOK a 1
theorem gap_checks : runs firstTwo 2 157 = true := by decide +kernel
theorem peak_checks :
    score 3 3 0 = 990280466770057042817432 ∧
    score 7 7 2 = 948079531460363523149460 := by decide +kernel

#print axioms gap_checks
#print axioms peak_checks
end TwoStep
open TwoStep

-- Exhaustive run in the Lean evaluator. The preceding two theorems use the kernel.
def main : IO Unit := do
  let mut pairs := 0
  let mut blocks := 0
  let mut peak := 0
  for m in [4:161] do
    let X := hi m
    let Y := lo m
    for b in [2:m/2+1] do
      let a := m-b
      if !(firstTwo a) || !(0 < lo a && lo a < X && 2*(X-lo a) ≤ Y) then
        throw (IO.userError s!"bad frame at {m},{b}")
      pairs := pairs+1
      let mut p := 0
      while lower a p < X do
        if p+1+Audit.l b > b then throw (IO.userError "degree failed")
        let value := score a b p
        if value ≥ K^3 then throw (IO.userError s!"failed {m},{b},{p}")
        peak := max peak value
        p := p+1
        blocks := blocks+1
  IO.println s!"pairs {pairs}, blocks {blocks}, maximum scaled numerator {peak}"
  if pairs != 6241 || blocks != 58691 || peak != 990280466770057042817432 then
    throw (IO.userError "wrong result")
'''
(p/'TwoStep.lean').write_text(s)
