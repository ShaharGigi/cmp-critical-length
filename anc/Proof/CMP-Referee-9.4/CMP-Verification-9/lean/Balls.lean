import Imports
-- Bounds for exact and rounded centers of the independent dyadic balls.
-- Variables in these lemmas are real numbers in common units.
namespace Audit.Balls
set_option maxHeartbeats 1200000

theorem plus {x y m n r s : ℝ} (hx : |x-m| ≤ r) (hy : |y-n| ≤ s) :
    |(x+y)-(m+n)| ≤ r+s := by
  rw [show x+y-(m+n) = (x-m)+(y-n) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem scale {x m r : ℝ} (hx : |x-m| ≤ r) (a : ℝ) :
    |x*a-m*a| ≤ r*|a| := by
  rw [←sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem times {x y m n r s : ℝ} (hx : |x-m| ≤ r) (hy : |y-n| ≤ s) :
    |x*y-m*n| ≤ |m| * s+|n| * r+r*s := by
  rw [show x*y-m*n=m*(y-n)+n*(x-m)+(x-m)*(y-n) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem reciprocal {x m r : ℝ} (hx : |x-m| ≤ r) (h : r < |m|) :
    |1/x-1/m| ≤ r/(|m| * (|m|-r)) := by
  have hr := (abs_nonneg _).trans hx
  have h0 := hr.trans_lt h
  have h1 : |m|-r ≤ |x| := by
    have he := abs_sub_abs_le_abs_sub m x
    rw [abs_sub_comm m x] at he
    linarith
  have h2 : 0 < |m|-r := sub_pos.mpr h
  have h3 := h2.trans_le h1
  rw [one_div,one_div,inv_sub_inv (abs_pos.mp h3) (abs_pos.mp h0),abs_div,abs_mul,
    abs_sub_comm m x,mul_comm |x|]
  exact div_le_div₀ hr hx (mul_pos h0 h2) (mul_le_mul_of_nonneg_left h1 h0.le)

theorem sign {x m r : ℝ} (hx : |x-m| ≤ r) (h : r < |m|) :
    (0 < x ∧ 0 < m) ∨ (x < 0 ∧ m < 0) := by
  rcases le_or_gt 0 m with hm|hm
  · rw [abs_of_nonneg hm] at h
    left;constructor <;> linarith [(abs_le.mp hx).1,abs_nonneg (x-m)]
  rw [abs_of_neg hm] at h
  right;constructor <;> linarith [(abs_le.mp hx).2]

-- Error budget for center truncation and a downward rounded radius.
theorem rounded {x m r c d ε : ℝ} (hx : |x-m| ≤ r)
    (hc : |m-c| ≤ ε) (hd : r ≤ d+ε) :
    |x-c| ≤ d+2*ε := by
  rw [show x-c=x-m+(m-c) by ring]
  exact (abs_add_le _ _).trans (by linarith)

-- With midpoint and radius floored separately, one unit need not suffice.
theorem tight_rounding : |(4:ℝ)-3| ≤ 1 ∧ |(5:ℝ)-5| ≤ 0 ∧
    ¬ |4*5/(16:ℝ)-⌊(3*5/(16:ℝ))⌋| ≤ (⌊(1*5/(16:ℝ))⌋:ℝ)+1 := by
  norm_num [abs_of_nonneg]

theorem floor_both {x m r : ℝ} (hx : |x-m| ≤ r) :
    |x-(⌊m⌋:ℝ)| ≤ (⌊r⌋:ℝ)+2 := by
  have hc : |m-(⌊m⌋:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one m]
  simpa using rounded hx hc (Int.lt_floor_add_one r).le

theorem mul_scaled {x y m n r s : ℝ} (hx : |x-m| ≤ r) (hy : |y-n| ≤ s)
    (S : ℝ) (hp : 0 < S) :
    |x*y/S-(⌊m*n/S⌋:ℝ)| ≤ (⌊(|m| * s+|n| * r+r*s)/S⌋:ℝ)+2 := by
  apply floor_both
  rw [←sub_div,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (times hx hy) hp.le
end Audit.Balls
