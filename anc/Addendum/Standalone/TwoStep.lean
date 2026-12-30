import Std
-- Only Nat and Bool arithmetic. An independent build without Mathlib.
notation "ℕ" => Nat
namespace Audit
def l (b : ℕ) := (3*b+9)/10
def v (b : ℕ) := if b ≤ 30 then 67 else if b ≤ 62 then 83 else 89
def omitAt (i j : ℕ) := if j < i then j else j+1
end Audit
namespace CMP8
def grid : List ℕ := [
  0,0,57634,69879,81825,93558,105128,116570,127907,139158,
  150334,161447,172504,183512,194477,205402,216292,227150,237978,248780,
  259556,270310,281043,291755,302449,313126,323787,334432,345062,355679,
  366283,376875,387455,398024,408582,419130,429669,440198,450719,461231,
  471735,482231,492719,503200,513674,524142,534603,545058,555506,565949,
  576386,586818,597244,607666,618082,628493,638900,649302,659699,670092,
  680481,690866,701247,711624,721997,732367,742733,753095,763454,773810,
  784162,794511,804857,815200,825540,835877,846211,856542,866871,877196,
  887520,897840,908158,918474,928787,939098,949406,959712,970016,980318,
  990617,1000915,1011210,1021503,1031794,1042084,1052371,1062656,1072940,1083221,
  1093501,1103779,1114055,1124329,1134602,1144873,1155142,1165410,1175676,1185940,
  1196203,1206465,1216725,1226983,1237240,1247495,1257749,1268002,1278253,1288503,
  1298751,1308998,1319244,1329489,1339732,1349974,1360215,1370454,1380692,1390929,
  1401165,1411400,1421633,1431866,1442097,1452327,1462556,1472784,1483011,1493236,
  1503461,1513685,1523907,1534129,1544349,1554569,1564788,1575005,1585222,1595438,
  1605653,1615866,1626079,1636291,1646503,1656713,1666922,1677131,1687338,1697545,
  1707751]
def lo (n : ℕ) := grid.getD n 0 - 2
def hi (n : ℕ) := grid.getD n 0 + 2
def runs (P : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => P (a+i) && runs P a i
end CMP8
open CMP8

namespace TwoStep
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
def lower (a i : Nat) : Nat :=
  let e := min a 7
  lo a + (if i = 0 then 0 else 31100+700*e) +
    (if i < 2 then 0 else 31100+440*e) + 31415*(i-2)
def g := 31415
def speed (a X q : ℕ) := decide (q^2*X^2 ≤ g^2*X^2+q^2*a*(a+1)*10000^2)
def stepOK (a i : ℕ) := let u := lower a i
                        let v := lower a (i+1)
                        decide (u<v) && speed a v (v-u)
def gap (a X : ℕ) := if speed a X 33600 then 33600 else g
def r (a X i : ℕ) := X-lower a i
def w (a X p j : ℕ) := max (g*j) (lower a (p+1+j)-X)
def K := 100000000
structure Fr where
  n : ℕ
  d : ℕ
def Fr.mul (f e : Fr) : Fr := ⟨f.n*e.n,f.d*e.d⟩
def Fr.cap (f : Fr) := f.n*K/f.d+1
def many (f : ℕ → Fr) : ℕ → Fr
  | 0 => ⟨1,1⟩
  | k+1 => (many f k).mul (f k)
def addUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => addUp f k+f k
def nf (a X c i j : ℕ) : Fr :=
  ⟨r a X i*(c+r a X j),gap a X*((i-j)+(j-i))*c⟩
def pf (a X Y p i j : ℕ) : Fr :=
  ⟨r a X i*(3*Y+2*w a X p j),3*Y*(r a X i+w a X p j)⟩
def cf (X Y c d h : ℕ) : Fr :=
  let u := (2*c+3*X)*d
  let v := 2*(3*Y-2*d)*c
  if h=0 then ⟨1,1⟩ else ⟨u^h,(u+v)*(u+2*v)^(h-1)⟩
def column (a b X Y p i : ℕ) : Fr :=
  let k := Audit.l b
  let c := w a X p k
  ((many (fun j => nf a X c i (Audit.omitAt i j)) p).mul
    (many (pf a X Y p i) k)).mul (cf X Y c (r a X i) (b-1-p-k))
def massCap (X Y t c : ℕ) :=
  let d := X-t
  let v := t+Y
  (Fr.mk (d^3*(X*(2*g+c)+2*c*(g+c))) (t*(2*g*c^3))).cap+
    (Fr.mk (d^3*(g+v)) (t*(g*v^2))).cap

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
