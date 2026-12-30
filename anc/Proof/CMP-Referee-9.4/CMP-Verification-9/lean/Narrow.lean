import Imports
import Mathlib.Tactic.LinearCombination
namespace SplitTest
noncomputable section
set_option maxHeartbeats 1000000

theorem pivot_square (a p x y : ℝ) (hp : p ≠ 0) :
    x^2 - 2*a*x*y + p*y^2 = (1-a^2/p)*x^2 + p*(y-a*x/p)^2 := by
  field_simp
  ring

-- Coefficient of z^2 in R(z)/(2k+1); X=x^2, t is r(x)/x.
theorem riccati_second (k X t : ℝ) :
    X*((1-k+X*t)*(1-2*k*t+X*t^2)+k*t) =
    (1-(k-X*t))*(X-k^2+(k-X*t)^2)+k*(k-(k-X*t)) := by ring

theorem negative_second (k d X : ℝ) (hk : 0 ≤ k) (hd : 1 ≤ d)
    (hX : k^2 ≤ X) (h : k^2 < d^2*(d-1)) :
    (1-d)*(X-k^2+d^2)+k*(k-d) < 0 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hX),
    mul_nonneg hk (show 0 ≤ d by linarith)]

-- Normalized backward Bessel-ratio bound. j=J/k, u=delta_(J+1)/k.
theorem backward (j u r z x : ℝ) (hj : 1 ≤ j) (hr : 0 < r)
    (hu : r ≤ u) (hz : 0 ≤ z) (hx : x ≤ 1+z) :
    (r-z)/(1+r) ≤ j-x/(j+u) := by
  have h : j+u>0 := by linarith
  have h' : 1+r>0 := by linarith
  calc
    _ = 1-(1+z)/(1+r) := by field_simp
    _ ≤ _ := sub_le_sub hj ((div_le_div_of_nonneg_right hx h.le).trans (div_le_div_of_nonneg_left (by linarith) h' (by linarith)))

def barrier (i z : ℝ) := 1/i - i*z/2

theorem half_bound (i z : ℝ) (hi : 1 ≤ i) (hz : i^2*z ≤ 1) :
    1/(2*i) ≤ barrier i z := by
  unfold barrier
  have h : 0 < i := by linarith
  rw [le_sub_iff_add_le]
  field_simp
  all_goals first | nlinarith | (rw [div_le_div_iff₀ (by positivity) (by positivity)];nlinarith [mul_le_mul_of_nonneg_left hz h.le])

theorem barrier_step (i z : ℝ) (hi : 1 ≤ i) (hz : 0 ≤ z)
    (bound : (i+1)^2*z ≤ 1) :
    barrier (i+1) z ≤ (barrier i z-z)/(1+barrier i z) := by
  have h : 0 < i := by linarith
  have h1 : 0 < i+1 := by linarith
  have hi' : i^2*z ≤ 1 := by
    exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith : i^2 ≤ (i+1)^2) hz) bound
  have hp : 0 < barrier i z := lt_of_lt_of_le (by positivity) (half_bound i z hi hi')
  rw [le_div_iff₀ (by linarith : 0 < 1 + barrier i z)]
  have hq : 0 ≤ 2*(i^2+i+1) - i^2*(i+1)^2*z := by
    nlinarith [mul_le_mul_of_nonneg_left bound (sq_nonneg i)]
  have ht := mul_nonneg hz hq
  unfold barrier
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg h.le ht]

theorem band_sufficient (k b d : ℝ) (hb : 1 ≤ b) (hk : 32*b^3 ≤ k)
    (hd : k ≤ 2*b*d) : 1 ≤ d ∧ k^2 < d^2*(d-1) := by
  have hp : 0 < b := by linarith
  have hq : 16*b^2 ≤ d := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith
  have h2 : 1 ≤ b^2 := by nlinarith
  have h3 : 1 ≤ d := by linarith
  have h4 : 0 < k := lt_of_lt_of_le (by positivity) hk
  refine ⟨h3,?_⟩
  have h5 := pow_le_pow_left₀ h4.le hd 2
  have hs : 4*b^2 < d-1 := by linarith
  nlinarith [mul_lt_mul_of_pos_left hs (sq_pos_of_pos (show 0 < d by linarith))]

end
end SplitTest
