import OscPolynomial
import Mathlib.Tactic.FinCases
open Complex Matrix
noncomputable section
namespace Osc
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

def cost (m x : ℝ) :=
  4*x^2*(x^2-m*(m-4))^2 + (5*m-15)*x^4 +
  (4*m^3+21*m^2-54*m+9)*x^2 + (24*m^4-60*m^3+78*m^2-45*m+9)

theorem costPos {m : ℝ} (hm : 4 ≤ m) (x : ℝ) : 0 < cost m x := by
  obtain ⟨v,hv,he⟩ := exists_nonneg_add_of_le hm
  rw [←he]
  have e : cost (4+v) x = 4*x^2*(x^2-(4+v)*v)^2 + (5*v+5)*x^4 +
    (4*v^3+69*v^2+306*v+385)*x^2 + (24*v^4+324*v^3+1662*v^2+3843*v+3381) := by
    unfold cost;ring
  rw [e]; positivity

theorem eliminate (a2 a3 a4 a5 a6 a7 a8 : ℂ) :
    (!![0,1,a2,a3,a4; 1,a2,a3,a4,a5; a2,a3,a4,a5,a6; a3,a4,a5,a6,a7; a4,a5,a6,a7,a8]).det =
    -((a4 + a2*a2*a2 - a3*a2 - a2*a3)*(a6 + a2*a3*a3 - a4*a3 - a3*a4)*(a8 + a2*a4*a4 - a5*a4 - a4*a5) - (a4 + a2*a2*a2 - a3*a2 - a2*a3)*(a7 + a2*a3*a4 - a4*a4 - a3*a5)*(a7 + a2*a3*a4 - a4*a4 - a3*a5) - (a5 + a2*a2*a3 - a3*a3 - a2*a4)*(a5 + a2*a2*a3 - a3*a3 - a2*a4)*(a8 + a2*a4*a4 - a5*a4 - a4*a5) + (a5 + a2*a2*a3 - a3*a3 - a2*a4)*(a7 + a2*a3*a4 - a4*a4 - a3*a5)*(a6 + a2*a2*a4 - a3*a4 - a2*a5) + (a6 + a2*a2*a4 - a3*a4 - a2*a5)*(a5 + a2*a2*a3 - a3*a3 - a2*a4)*(a7 + a2*a3*a4 - a4*a4 - a3*a5) - (a6 + a2*a2*a4 - a3*a4 - a2*a5)*(a6 + a2*a3*a3 - a4*a3 - a3*a4)*(a6 + a2*a2*a4 - a3*a4 - a2*a5)) := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  simp only [det_succ_row_zero (n:=3),Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  simp only [det_fin_three,submatrix_apply]
  simp only [←add_assoc]
  change (-1:ℂ)^0*0*((-1:ℂ)^0*a2*(a4*a6*a8 - a4*a7*a7 - a5*a5*a8 + a5*a7*a6 + a6*a5*a7 - a6*a6*a6)+(-1:ℂ)^1*a3*(a3*a6*a8 - a3*a7*a7 - a5*a4*a8 + a5*a7*a5 + a6*a4*a7 - a6*a6*a5)+(-1:ℂ)^2*a4*(a3*a5*a8 - a3*a7*a6 - a4*a4*a8 + a4*a7*a5 + a6*a4*a6 - a6*a5*a5)+(-1:ℂ)^3*a5*(a3*a5*a7 - a3*a6*a6 - a4*a4*a7 + a4*a6*a5 + a5*a4*a6 - a5*a5*a5)) +
    (-1:ℂ)^1*1*((-1:ℂ)^0*1*(a4*a6*a8 - a4*a7*a7 - a5*a5*a8 + a5*a7*a6 + a6*a5*a7 - a6*a6*a6)+(-1:ℂ)^1*a3*(a2*a6*a8 - a2*a7*a7 - a5*a3*a8 + a5*a7*a4 + a6*a3*a7 - a6*a6*a4)+(-1:ℂ)^2*a4*(a2*a5*a8 - a2*a7*a6 - a4*a3*a8 + a4*a7*a4 + a6*a3*a6 - a6*a5*a4)+(-1:ℂ)^3*a5*(a2*a5*a7 - a2*a6*a6 - a4*a3*a7 + a4*a6*a4 + a5*a3*a6 - a5*a5*a4)) +
    (-1:ℂ)^2*a2*((-1:ℂ)^0*1*(a3*a6*a8 - a3*a7*a7 - a5*a4*a8 + a5*a7*a5 + a6*a4*a7 - a6*a6*a5)+(-1:ℂ)^1*a2*(a2*a6*a8 - a2*a7*a7 - a5*a3*a8 + a5*a7*a4 + a6*a3*a7 - a6*a6*a4)+(-1:ℂ)^2*a4*(a2*a4*a8 - a2*a7*a5 - a3*a3*a8 + a3*a7*a4 + a6*a3*a5 - a6*a4*a4)+(-1:ℂ)^3*a5*(a2*a4*a7 - a2*a6*a5 - a3*a3*a7 + a3*a6*a4 + a5*a3*a5 - a5*a4*a4)) +
    (-1:ℂ)^3*a3*((-1:ℂ)^0*1*(a3*a5*a8 - a3*a7*a6 - a4*a4*a8 + a4*a7*a5 + a6*a4*a6 - a6*a5*a5)+(-1:ℂ)^1*a2*(a2*a5*a8 - a2*a7*a6 - a4*a3*a8 + a4*a7*a4 + a6*a3*a6 - a6*a5*a4)+(-1:ℂ)^2*a3*(a2*a4*a8 - a2*a7*a5 - a3*a3*a8 + a3*a7*a4 + a6*a3*a5 - a6*a4*a4)+(-1:ℂ)^3*a5*(a2*a4*a6 - a2*a5*a5 - a3*a3*a6 + a3*a5*a4 + a4*a3*a5 - a4*a4*a4)) +
    (-1:ℂ)^4*a4*((-1:ℂ)^0*1*(a3*a5*a7 - a3*a6*a6 - a4*a4*a7 + a4*a6*a5 + a5*a4*a6 - a5*a5*a5)+(-1:ℂ)^1*a2*(a2*a5*a7 - a2*a6*a6 - a4*a3*a7 + a4*a6*a4 + a5*a3*a6 - a5*a5*a4)+(-1:ℂ)^2*a3*(a2*a4*a7 - a2*a6*a5 - a3*a3*a7 + a3*a6*a4 + a5*a3*a5 - a5*a4*a4)+(-1:ℂ)^3*a4*(a2*a4*a6 - a2*a5*a5 - a3*a3*a6 + a3*a5*a4 + a4*a3*a5 - a4*a4*a4)) = _
  ring

def b22 (m _x : ℂ) := -4*m^2 + 4*m
def b23 (m x : ℂ) := -16*m^3 + 32*m^2 + 4*m*x^2 - 12*m
def b24 (m x : ℂ) := -48*m^4 + 168*m^3 + 24*m^2*x^2 - 168*m^2 - 24*m*x^2 + 48*m
def b33 (m x : ℂ) := -64*m^4 + 208*m^3 + 28*m^2*x^2 - 184*m^2 - 20*m*x^2 + 48*m
def b34 (m x : ℂ) := -192*m^5 + 960*m^4 + 128*m^3*x^2 - 1584*m^3 - 256*m^2*x^2 + 1056*m^2 - 8*m*x^4 + 120*m*x^2 - 240*m
def b44 (m x : ℂ) := -576*m^6 + 4032*m^5 + 512*m^4*x^2 - 10320*m^4 - 1824*m^3*x^2 + 12384*m^3 - 80*m^2*x^4 + 2080*m^2*x^2 - 6960*m^2 + 80*m*x^4 - 768*m*x^2 + 1440*m

theorem factors (m x : ℂ) :
    ((b22 m x)*(b33 m x)*(b44 m x) - (b22 m x)*(b34 m x)*(b34 m x) - (b23 m x)*(b23 m x)*(b44 m x) + (b23 m x)*(b34 m x)*(b24 m x) + (b24 m x)*(b23 m x)*(b34 m x) - (b24 m x)*(b33 m x)*(b24 m x)) =
    256*m^3*(m-2)*(m-1)*(4*x^2*(x^2-m*(m-4))^2 + (5*m-15)*x^4 +
    (4*m^3+21*m^2-54*m+9)*x^2 + (24*m^4-60*m^3+78*m^2-45*m+9)) := by
  unfold b22 b23 b24 b33 b34 b44
  ring

theorem eqb22 (m : ℕ) (x : ℝ) :
    (val x (S m 4)) + (val x (S m 2))*(val x (S m 2))*(val x (S m 2)) - (val x (S m 3))*(val x (S m 2)) - (val x (S m 2))*(val x (S m 3)) = b22 m x := by
  simp only [S,valX,map_zero,map_mul,map_sub,map_add,map_pow,map_one,map_natCast,map_ofNat,b22]
  push_cast
  ring

theorem eqb23 (m : ℕ) (x : ℝ) :
    (val x (S m 5)) + (val x (S m 2))*(val x (S m 2))*(val x (S m 3)) - (val x (S m 3))*(val x (S m 3)) - (val x (S m 2))*(val x (S m 4)) = b23 m x := by
  simp only [S,valX,map_zero,map_mul,map_sub,map_add,map_pow,map_one,map_natCast,map_ofNat,b23]
  push_cast
  ring

theorem eqb24 (m : ℕ) (x : ℝ) :
    (val x (S m 6)) + (val x (S m 2))*(val x (S m 2))*(val x (S m 4)) - (val x (S m 3))*(val x (S m 4)) - (val x (S m 2))*(val x (S m 5)) = b24 m x := by
  simp only [S,valX,map_zero,map_mul,map_sub,map_add,map_pow,map_one,map_natCast,map_ofNat,b24]
  push_cast
  ring

theorem eqb33 (m : ℕ) (x : ℝ) :
    (val x (S m 6)) + (val x (S m 2))*(val x (S m 3))*(val x (S m 3)) - (val x (S m 4))*(val x (S m 3)) - (val x (S m 3))*(val x (S m 4)) = b33 m x := by
  simp only [S,valX,map_zero,map_mul,map_sub,map_add,map_pow,map_one,map_natCast,map_ofNat,b33]
  push_cast
  ring

theorem eqb34 (m : ℕ) (x : ℝ) :
    (val x (S m 7)) + (val x (S m 2))*(val x (S m 3))*(val x (S m 4)) - (val x (S m 4))*(val x (S m 4)) - (val x (S m 3))*(val x (S m 5)) = b34 m x := by
  simp only [S,valX,map_zero,map_mul,map_sub,map_add,map_pow,map_one,map_natCast,map_ofNat,b34]
  push_cast
  ring

theorem eqb44 (m : ℕ) (x : ℝ) :
    (val x (S m 8)) + (val x (S m 2))*(val x (S m 4))*(val x (S m 4)) - (val x (S m 5))*(val x (S m 4)) - (val x (S m 4))*(val x (S m 5)) = b44 m x := by
  simp only [S,valX,map_zero,map_mul,map_sub,map_add,map_pow,map_one,map_natCast,map_ofNat,b44]
  push_cast
  ring


theorem five_formula (m : ℕ) (x : ℝ) : val x (symbolic m 5).det =
    -256*(m:ℂ)^3*(m-2)*(m-1)*cost m x := by
  rw [RingHom.map_det]
  let a := fun n => val x (S m n)
  have h : (val x).mapMatrix (symbolic m 5) =
      !![0,1,a 2,a 3,a 4; 1,a 2,a 3,a 4,a 5; a 2,a 3,a 4,a 5,a 6;
        a 3,a 4,a 5,a 6,a 7; a 4,a 5,a 6,a 7,a 8] := by
    ext i j
    change val x (S m (i.val+j.val)) = _
    fin_cases i <;> fin_cases j <;> first | rfl | simp [a,S]
  rw [h,eliminate]
  unfold a
  rw [eqb22,eqb23,eqb24,eqb33,eqb34,eqb44,factors]
  unfold cost
  push_cast
  ring

theorem three_formula (m : ℕ) (x : ℝ) : val x (symbolic m 3).det =
    4*(m:ℂ)*(m-1) := by
  rw [RingHom.map_det,det_fin_three]
  let a := fun n => val x (S m n)
  change a 0*a 2*a 4 - a 0*a 3*a 3 - a 1*a 1*a 4 + a 1*a 3*a 2 +
    a 2*a 1*a 3 - a 2*a 2*a 2 = _
  simp only [a,S,valX,map_zero,map_mul,map_sub,map_add,map_pow,map_one,map_natCast,map_ofNat]
  push_cast
  ring

open CMP6
theorem roots_five {m : ℕ} {x : ℝ} (hm : 4 ≤ m) (hx : 0<x) (hz : sph x m=0) :
    tau m 5 x ≠ 0 := by
  apply tau_of_value hx hz
  rw [five_formula]
  have h : (m:ℂ) ≠ 0 := by exact_mod_cast (show m≠0 by omega)
  have h1 : (m:ℂ) ≠ 1 := by exact_mod_cast (show m≠1 by omega)
  have h2 : (m:ℂ) ≠ 2 := by exact_mod_cast (show m≠2 by omega)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ h)) (sub_ne_zero.mpr h2)) (sub_ne_zero.mpr h1))
    (ofReal_ne_zero.mpr (costPos (by exact_mod_cast hm) _).ne')

theorem roots_three {m : ℕ} {x : ℝ} (hm : 2 ≤ m) (hx : 0<x) (hz : sph x m=0) :
    tau m 3 x ≠ 0 := by
  apply tau_of_value hx hz
  rw [three_formula]
  have h : (m:ℂ) ≠ 0 := by exact_mod_cast (show m≠0 by omega)
  have h1 : (m:ℂ) ≠ 1 := by exact_mod_cast (show m≠1 by omega)
  exact mul_ne_zero (mul_ne_zero (by norm_num) h) (sub_ne_zero.mpr h1)
end Osc
