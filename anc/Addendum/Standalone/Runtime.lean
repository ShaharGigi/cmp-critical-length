import IntervalTest
open CMP8 CMP9
-- Runtime only. No axiom asserts the result.
def main : IO Unit := do
  if !(runs rowsOK 2 159 && runs gridOK 2 151 && runs rowFits 153 8) then
    throw (IO.userError "precheck failed")
  let mut nf := 0
  let mut nl := 0
  let mut nc := 0
  let mut nb := 0
  for m in [4:161] do
    if !row m then throw (IO.userError s!"failed row {m}")
    for b in [2:m/2+1] do
      if fits (m-b) b then
        nf := nf+1
      else
        if m>152 || !(verify (m-b) b) then throw (IO.userError "unchecked pair")
        nl := nl + 1
        nb := nb + bound (m-b) (hi m) 21
        if gap (m-b) (hi m) == 33600 then nc := nc + 1
  IO.println s!"Screened {nf}, local {nl}, blocks {nb}, 3.36-gap {nc}"
  if nf != 3790 || nl != 2451 || nc != 2448 || nb != 17147 then
    throw (IO.userError "bad counts")
