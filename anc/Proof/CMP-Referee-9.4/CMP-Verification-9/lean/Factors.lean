import Imports
import Mathlib.Tactic.LinearCombination
namespace CMP
noncomputable section
set_option maxHeartbeats 1000000

-- Two cross ratios. D,E are distances of negative poles from x in the
-- original root variable. t is the distance of a cancelled positive pole.
theorem negative_cross (x D E s : ℝ) (hx : 0 < x) (hd : 0 < D)
    (he : 0 < E) (hne : D ≠ E) :
    (s-(1-x/E))/((1-x/D)-(1-x/E)) = D*(1+(s-1)*E/x)/(D-E) := by
  have hde : D-E ≠ 0 := sub_ne_zero.mpr hne
  have hdx : x*D-x*E ≠ 0 := by rw [←mul_sub];exact mul_ne_zero hx.ne' hde
  have hn : (1-x/D)-(1-x/E) ≠ 0 := by
    intro h;field_simp at h;apply hdx;linarith
  rw [div_eq_div_iff hn hde]
  field_simp
  ring

theorem positive_cross (x D t s : ℝ) (hx : 0 < x) (hd : 0 < D)
    (ht : 0 < t) :
    (1+x/t-s)/((1+x/t)-(1-x/D)) = (1+(1-s)*t/x)/(1+t/D) := by
  have h : 0 < (1+x/t)-(1-x/D) := by
    linarith [show 0 < x/t by positivity,show 0 < x/D by positivity]
  rw [div_eq_div_iff h.ne' (by positivity)]
  field_simp
  ring

theorem positive_factor (u v s : ℝ) (hs' : s ≤ 1)
    (hv : 0 ≤ v) (h : v ≤ u) :
    (1+s*u)/(1+u) ≤ (1+s*v)/(1+v) := by
  have hu : 0 ≤ u := hv.trans h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr h)]

-- The lower bound for the argument of the hyperbolic Chebyshev polynomial.
theorem exterior (x t G : ℝ) (hx : 0 < x) (ht : 0 < t) (hg : 0 < G)
    (hs : t ≤ x/2) (hL : t/G ≤ 17/15) :
    53/28 ≤ 1+2*((x-t)/t+1/3)/(2/3+x/G) := by
  have hm : t*x ≤ 17/15*x*G := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).mp hL) hx.le
    linarith
  rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hs hg.le]

theorem exterior_small (x t G : ℝ) (hx : 0 < x) (ht : 0 < t) (hg : 0 < G)
    (hs : t ≤ x/10) (hL : t/G ≤ 17/15) :
    85/36 ≤ 1+2*((x-t)/t+1/3)/(2/3+x/G) := by
  have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).mp hL) hx.le
  rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hs hg.le]

-- Use an explicit test vector in the Jacobi variational problem.
theorem trial_bound (m : ℝ) (hm : 161 ≤ m) :
    (m+1/2)*(1+(4/5)^2)/(2*(4/5))+
    (1+4*(4/5)^2+(4/5)^4)/(2*(4/5)*(1-(4/5)^2)) <
    531/500*(m+3/2) := by norm_num; linarith

theorem oscillation (m a x : ℝ) (hm : 161 ≤ m) (ha : m ≤ 2*a)
    (hx : 0 < x) (h : x ≤ 531/500*(m+3/2)) :
    1-a*(a+1)/x^2 ≤ (89/100)^2 := by
  have h1 : 46/100*x ≤ a := by linarith
  have h2 := pow_le_pow_left₀ (show 0 ≤ 46/100*x by positivity) h1 2
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg x]

theorem oscillation_mid (m a x : ℝ) (hm : 161 ≤ m) (ha : m-a ≤ 62)
    (hx : 0 < x) (h : x ≤ 531/500*(m+3/2)) :
    1-a*(a+1)/x^2 ≤ (83/100)^2 := by
  have h1 : 56/100*x ≤ a := by linarith
  have h2 := pow_le_pow_left₀ (show 0 ≤ 56/100*x by positivity) h1 2
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg x]

theorem oscillation_small (m a x : ℝ) (hm : 161 ≤ m) (ha : m-a ≤ 30)
    (hx : 0 < x) (h : x ≤ 531/500*(m+3/2)) :
    1-a*(a+1)/x^2 ≤ (67/100)^2 := by
  have h1 : 75/100*x ≤ a := by linarith
  have h2 := pow_le_pow_left₀ (show 0 ≤ 75/100*x by positivity) h1 2
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg x]
end
end CMP
