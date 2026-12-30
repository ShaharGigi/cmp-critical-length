import Imports
open Real
noncomputable section
namespace Constants75
set_option maxHeartbeats 1500000

theorem exp82 : exp (82/100) < 2271/1000 := by
  have t := Real.exp_bound (x := (82/100)) (by rw [abs_of_pos (by norm_num : (0:ℝ)<82/100)]; norm_num) (n := 7) (by decide)
  have u := (abs_le.mp t).2
  rw [abs_of_pos (by norm_num : (0:ℝ)<82/100)] at u
  norm_num
  norm_num [Finset.sum_range_succ,Nat.factorial] at u
  linarith

theorem endpoint {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hq2 : q^2 = 16/3) (hr2 : r^2 = 55/9) :
    q + 3 * Real.log (56/(76+9*q*r)) < -(15/100) := by
  have aq : 2309/1000 < q := by nlinarith
  have ar : 2472/1000 < r := by nlinarith
  have bq : q < 231/100 := by nlinarith
  have d : 0 < 76+9*q*r := by positivity
  have e : 56/(76+9*q*r) ≤ exp (-(82/100)) := by
    rw [Real.exp_neg,← one_div, div_le_div_iff₀ d (Real.exp_pos _)]
    nlinarith [exp82, mul_pos (sub_pos.mpr aq) (sub_pos.mpr ar)]
  have f := (Real.log_le_iff_le_exp (by positivity : 0 < 56/(76+9*q*r))).mpr e
  linarith

theorem slope {r q t : ℝ} (hr : 0 ≤ r) (hr2 : r^2 = 55/9)
    (hq : 0 < q) (hqu : q ≤ 8/3) (ht : 0 ≤ t) (hl : t ≤ 4/3) :
    69/100 < (3*r/(t+1)-t)/q := by
  have ar : 2472/1000 < r := by nlinarith
  rw [lt_div_iff₀ hq,lt_sub_iff_add_lt,lt_div_iff₀ (by linarith : 0 < t+1)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hqu) (sub_nonneg.mpr hl)]

theorem exp42 : Real.exp (-(42/100)) < 66/100 := by
  have h := Real.sum_le_exp_of_nonneg (x := 42/100) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
  linarith

theorem leakage (c : ℝ) (hc : 7/5 ≤ c) :
    Real.exp (-(3/10)*c)/(Real.pi*(69/100)) < 31/100 := by
  have h := (Real.exp_le_exp.mpr (show -(3/10)*c ≤ -(42/100) by linarith)).trans_lt exp42
  rw [div_lt_iff₀ (by positivity)]
  linarith [Real.pi_gt_d2]

theorem large_moment (c N T M : ℝ) (hc : 7/5 ≤ c) (hn : 0 < N)
    (hi : M ≤ Real.exp (-(3/10)*c)/(Real.pi*(69/100))*N)
    (ho : (4/3)^2*(N-M) ≤ T) : 11*N < 9*T := by
  linarith [mul_lt_mul_of_pos_right (leakage c hc) hn]

theorem small_moment (c N T : ℝ) (hc : 0 < c) (hu : c ≤ 7/5) (hn : 0 < N)
    (hp : Real.pi^2*N ≤ (2*c)^2*T) : 11*N < 9*T := by
  have hq : (314/100:ℝ)^2 < Real.pi^2 := by nlinarith [Real.pi_gt_d2]
  have hc' : (2*c)^2 ≤ (14/5:ℝ)^2 := by nlinarith
  have ht : 0 ≤ T := by
    by_contra! hf
    have hneg := mul_neg_of_pos_of_neg (sq_pos_of_pos (by linarith : 0 < 2*c)) hf
    linarith [mul_pos (sq_pos_of_pos Real.pi_pos) hn]
  linarith [mul_le_mul_of_nonneg_right hc' ht, mul_lt_mul_of_pos_right hq hn]

-- Geometry of the shifted slit on 1/3 ≤ t < 1.
theorem shifted_slit (t : ℝ) (hl : 1/3 ≤ t) (ht : t < 1) :
    4 < 6-2*t ∧ (1+t)^2 ≤ (6-2*t)*t ∧
    (5/6)*(1-t) ≤ (1-t)*(5+t)/(6-2*t) ∧
    (6-2*t) ≤ (2*(1+(1-t)/4))^2 := by
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · nlinarith
  · rw [le_div_iff₀ (by linarith : 0 < 6-2*t)]
    nlinarith
  · nlinarith [sq_nonneg (1-t)]

theorem interior_decay (a u t : ℝ) (ht : t < 1) (hu : 0 < u)
    (hu2 : (5/6)*(1-t) ≤ u^2) (ha : a ≤ 2*(1+(1-t)/4)) :
    a*u < 2*(u + u^3/3) := by
  have h : a < 2*(1+u^2/3) := by linarith
  nlinarith [mul_lt_mul_of_pos_right h hu]

-- The obstruction depends only on the sign of the extrapolation.
theorem flip_label (s p v : ℝ) (hs : s^2=1) (hp : 1 < s*p) (hv : 0 < v) :
    (s-p)^2/v < (-s-p)^2/v ∧ s*(s-p)/v < 0 := by
  constructor
  · apply div_lt_div_of_pos_right _ hv
    nlinarith
  · apply div_neg_of_neg_of_pos _ hv
    nlinarith
end Constants75
