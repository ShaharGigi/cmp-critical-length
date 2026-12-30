import Imports
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Next76
open Filter Topology Real
-- Formal identities for the new asymptotic calculation in log scale.
def phi (b v r : ℝ) := -b*v+4*b^2*(v^2-r)
def Q (b h : ℝ) := b*h^2-(3*b+b^2)*h^3/2
def logM (b h : ℝ) := -b*h^2+(b+b^2)*h^3
def B (b h : ℝ) := b*h-2*b*h^2+13*b*h^3/4
def C (b h : ℝ) := b^2*h^3/4

-- v = 1/2 - b h^2/2 + O(h^3); x is cos(theta), h=1/n.
theorem Fourier_terms (b x h : ℝ) :
    -2*b*(h*(x^2-1/2) + h^2*(1/2-2*x^2) + h^3*(3*x^2-1/2+b/2)) +
    h^3/2*((-b+4*b^2)*(x^2-1/2) - 4*b^2*(x^4-3/8) - 2*phi b (1/2) (3/8)) =
    Q b h - B b h*(2*x^2-1) - C b h*(8*x^4-8*x^2+1) := by
  unfold Q B C phi; ring

theorem combine (b h : ℝ) : Q b h + logM b h/2 = b*h^2/2-b*h^3 := by
  unfold Q logM;ring

-- A two-sided weighted error squeeze needs only alternation, not stationarity.
theorem log_squeeze (M e b h A D : ℝ) (hm : 0 < M) (he : 0 < e)
    (hM : |log M - logM b h| ≤ A*h^4)
    (lower : Q b h-D*h^4 ≤ log e) (upper : log e ≤ Q b h+D*h^4) :
    |log (e*√M) - (b*h^2/2-b*h^3)| ≤ (D+A/2)*h^4 := by
  rw [log_mul he.ne' (sqrt_pos_of_pos hm).ne',log_sqrt hm.le,←combine]
  rcases abs_le.mp hM with ⟨l,u⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

-- Turn an explicit log-error bound into the leading relative gap limit.
theorem relative_limit (e h : ℕ → ℝ) (b K : ℝ)
    (he : ∀ n, 0 < e n) (hh : ∀ n, 0 < h n)
    (hz : Tendsto h atTop (𝓝 0))
    (rem : ∀ᶠ n in atTop, |log (e n) - (b*h n^2/2-b*h n^3)| ≤ K*h n^4) :
    Tendsto (fun n => (e n-1)/(h n)^2) atTop (𝓝 (b/2)) := by
  have low := (tendsto_const_nhds (x:=b/2) |>.sub (hz.const_mul b)).sub
      ((hz.pow 2).const_mul K)
  have high := (tendsto_const_nhds (x:=b/2) |>.sub (hz.const_mul b)).add
      ((hz.pow 2).const_mul K)
  have hl : Tendsto (fun n => log (e n) / h n^2) atTop (𝓝 (b/2)) := by
    norm_num at low high
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    · filter_upwards [rem] with n hn
      rw [le_div_iff₀ (sq_pos_of_pos (hh n))]
      linarith [(abs_le.mp hn).1]
    · filter_upwards [rem] with n hn
      rw [div_le_iff₀ (sq_pos_of_pos (hh n))]
      linarith [(abs_le.mp hn).2]
  have lz : Tendsto (fun n => log (e n)) atTop (𝓝 0) := by
    have hp := hl.mul (hz.pow 2)
    norm_num at hp
    exact hp.congr (fun n => div_mul_cancel₀ (log (e n)) (sq_pos_of_pos (hh n)).ne')
  have ez : Tendsto e atTop (𝓝 1) := by
    simpa [Real.exp_log (he _)] using lz.rexp
  have lp (n : ℕ) : log (e n) ≤ e n-1 := log_le_sub_one_of_pos (he n)
  have up (n : ℕ) : e n-1 ≤ e n*log (e n) := by
    have l := log_le_sub_one_of_pos (inv_pos.mpr (he n))
    rw [log_inv] at l
    have p := mul_le_mul_of_nonneg_left l (he n).le
    rw [mul_sub,mul_inv_cancel₀ (he n).ne'] at p
    linarith
  have hi := ez.mul hl
  rw [one_mul] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hi
  · intro n; exact div_le_div_of_nonneg_right (lp n) (sq_nonneg _)
  · intro n; dsimp; rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right (up n) (sq_nonneg _)
end Next76
