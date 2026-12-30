import Std
-- Only Nat and Bool arithmetic. An independent build without Mathlib.
notation "ℕ" => Nat
namespace Audit
def l (b : ℕ) := (3*b+9)/10
def v (b : ℕ) := if b ≤ 30 then 67 else if b ≤ 62 then 83 else 89
def omitAt (i j : ℕ) := if j < i then j else j+1
end Audit
namespace CMP8
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
def upperRows (t d : ℕ) : ℕ → ℕ → List ℕ → Bool
  | u,v,[] => decide (0<u ∧ v=0)
  | u,v,w::L => decide (10000*d*v ≤ t*(u+w)) && upperRows t (d+2) v w L
def lowerRows (t d : ℕ) : ℕ → ℕ → List ℕ → Bool
  | u,v,[] => decide (u=v ∧ 2*t ≤ 10000*d)
  | u,v,w::L => decide (t*(u+w) ≤ 10000*d*v) && lowerRows t (d+2) v w L
def shoot (d t guard : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0,u,v,L => u::v::L
  | k+1,u,v,L => shoot d t guard k ((10000*(d+2*k)*u+guard)/t-v) u (v::L)

def upperCheck (n t : ℕ) := match shoot (2*n+3) t (t-1) 30 1000000000 0 [] with
  | u::v::L => decide (u=0) && upperRows t (2*n+3) u v L
  | _ => false
def lowerCheck (n t : ℕ) := match shoot (2*n+3) t 0 30 1000000000 1000000000 [] with
  | u::v::L => decide (0<u) && lowerRows t (2*n+3) u v L
  | _ => false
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
def rowsOK (n : ℕ) := lowerCheck n (lo n) && upperCheck n (hi n)
def runs (P : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => P (a+i) && runs P a i
theorem from_runs {P : ℕ → Bool} {a k i : ℕ} (hc : runs P a k=true)
    (hl : a ≤ i) (hu : i < a+k) : P i=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [runs,Bool.and_eq_true] at hc
    by_cases h : i=a+k
    · rw [h];exact hc.1
    exact ih hc.2 (by omega)
theorem all_brackets : runs rowsOK 2 159=true := by decide +kernel
def mult (b : ℕ) := if b ≤ 10 then 10 else 2
def fits (a b : ℕ) : Bool :=
  let U := hi (a+b)
  let D := U-lo a
  decide (50*D ≤ 31415*17*b ∧ mult b*D ≤ U ∧
    mult b*D ≤ 2*(2*a+3)*10000 ∧
    10000*U^2 ≤ Audit.v b^2*U^2+10000*a*(a+1)*10000^2)
def rowFits (m : ℕ) := runs (fun b => fits (m-b) b) 2 (m/2-1)
theorem final_rows : runs rowFits 153 8=true := by decide +kernel
end CMP8
