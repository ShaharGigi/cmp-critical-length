import Critical
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Real
noncomputable section
namespace Next75
set_option maxHeartbeats 1200000

-- Evaluate the cutoff at the proposed moment radius.
theorem dilation (R c b : ℝ) (hr : 0 < R)
    (hb : 2*R*c ≤ b) (hR : 320 ≤ 293*R^2)
    (T N : ℝ) (hn : 0 < N) (h : ∀ u : ℝ, 0 < u → 2*u*c ≤ b → u^2*N < T) :
    320*N < 293*T := by
  linarith [h R hr hb,mul_le_mul_of_nonneg_right hR hn.le]

-- Every m>=1 corresponds to 0<h=m^(-2/3)<=1.
theorem near_center (z : ℝ) (hz : 1 ≤ z) :
    z^2 * exp (-(12/100)*z^3+z/5) ≤ 5/2 := by
  have h0 : 0 ≤ z := by linarith
  have hu : z^2 ≤ 4 * exp (z-2) := by
    have hp := add_one_le_exp (z/2-1)
    have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ z/2-1+1) hp 2
    rw [show z-2 = (z/2-1)+(z/2-1) by ring,exp_add]
    nlinarith
  have hx : z-2 + (-(12/100)*z^3+z/5) ≤ -(1/2) := by
    nlinarith [mul_nonneg (sq_nonneg (z-11/6)) (by linarith : 0 ≤ z+2*(11/6))]
  apply (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans
  rw [mul_assoc,←exp_add]
  have he : 8/5 ≤ exp (1/2) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8+1) (add_one_le_exp (1/8)) 4
    rw [←exp_nat_mul] at h
    norm_num at h
    linarith
  have hh := exp_le_exp.mpr hx
  rw [exp_neg,inv_eq_one_div] at hh
  have w := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8/5) he
  linarith

theorem cubic_edge (v : ℝ) (hv : 0 ≤ v) :
    13*v/10 - 2*v^3/3 ≤ 7/10 := by
  nlinarith [mul_nonneg (sq_nonneg (v-129/160))
    (by linarith : 0 ≤ v+2*(129/160))]

theorem tail_edge (v : ℝ) (hv : 7/5 ≤ v) :
    13/10 - 2*v^2 ≤ -(9/5)*v := by nlinarith

theorem alternate_slit (s : ℝ) :
    7*s/10 - 2/3 - 2*s/5 - 2*s^2/7 ≤ -(57/100) := by
  nlinarith [sq_nonneg (s-21/40)]

theorem tail_other (v : ℝ) (hv : 29/20 ≤ v) :
    24/100 - (171/100)*v^2 ≤ -(9/4)*v := by nlinarith

-- The Jacobian coefficient divided by A. The integral uses the full coefficient.
theorem jac_bound (A b : ℝ) (hA : 2 ≤ A) (hb : 4/3 ≤ b) (hu : A ≤ 3) :
    A^2*(A+b-2)/(b*(A+b)) ≤ 183/50 := by
  have h1 : 0 < b*(A+b) := mul_pos (by linarith) (by linarith)
  have h2 : A*(A+b-2)/(b*(A+b)) ≤ 61/50 := by
    rw [div_le_iff₀ h1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hA)]
  rw [show A^2*(A+b-2)/(b*(A+b)) = A*(A*(A+b-2)/(b*(A+b))) by ring]
  have ha : 0 ≤ A := by linarith
  linarith [mul_le_mul_of_nonneg_left h2 ha]

theorem exp07 : exp (7/10) < 202/100 := by
  have t := Real.exp_bound (x := (7/10)) (by rw [abs_of_pos (by norm_num : (0:ℝ)<7/10)]; norm_num) (n := 7) (by decide)
  have u := (abs_le.mp t).2
  rw [abs_of_pos (by norm_num : (0:ℝ)<7/10)] at u
  norm_num [Finset.sum_range_succ,Nat.factorial] at u
  linarith

-- Sum the three contributions to the lost second moment, normalized by h(2+h).
theorem edge_budget (i j k : ℝ) (hi : i ≤ 4/7)
    (hc : j ≤ 9/4+183/50/45) (hk : k ≤ 18/100) :
    i+j+k < π := by
  linarith [pi_gt_d2]

theorem slit_change (A b h v : ℝ) (a0 : 0 < A) (b0 : 0 < b) (h0 : 0 < h)
    (ha : b < A) :
    (((A-1)^2-(b-1)^2)*A/(h*A*(A^2-b^2))) * (A^2*h*v/b) =
       A^2*(A+b-2)/(b*(A+b))*v := by
  have hh : 0 < A^2-b^2 := by nlinarith
  field_simp
  ring

theorem exp_majorant (x : ℝ) (hx : x ≤ 7/10) :
    exp x ≤ 1/(1-x/64)^64 := by
  have h0 : 0 < 1-x/64 := by linarith
  have h := add_one_le_exp (-x/64)
  rw [show -x/64+1 = 1-x/64 by ring] at h
  have u := pow_le_pow_left₀ h0.le h 64
  rw [←exp_nat_mul, show (↑(64:ℕ):ℝ)*(-x/64) = -x by norm_num; ring,exp_neg] at u
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left u (exp_pos x).le).trans_eq (mul_inv_cancel₀ (exp_pos x).ne')

theorem edge_moment (h N T i j k : ℝ) (hh : 0 < h) (hn : 0 < N)
    (mass : π*((1+h)^2*N - T) ≤ h*(2+h)*N*(i+j+k)) (budget : i+j+k < π) :
    N < T := by
  have ht := mul_lt_mul_of_pos_left budget (by positivity : 0 < h*(2+h)*N)
  apply lt_of_mul_lt_mul_left _ pi_pos.le
  linarith
end Next75
