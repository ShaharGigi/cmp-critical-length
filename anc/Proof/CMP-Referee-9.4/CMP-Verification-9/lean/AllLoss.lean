import Pairs
import Threshold
open Finset CMP Real
noncomputable section
namespace Audit
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

theorem T_pos (b : ℕ) : 0 < T b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem A_cap (b : ℕ) (hb : 500 ≤ b) :
    A b^1000 ≤ (16/11:ℝ)^500 * (11/16)^(150*b) := by
  have ha := pow_le_pow_left₀ (sq_nonneg _) (A_pair b hb) 500
  rw [←pow_mul,←pow_mul] at ha
  refine ha.trans ?_
  have hl : 150*b ≤ (l b-1)*500+500 := by unfold l;omega
  have hu := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 11/16) (by norm_num) hl
  rw [pow_add] at hu
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (11/16)^500 by positivity)
  rw [mul_right_comm,←mul_pow, show (16/11:ℝ)*(11/16)=1 by norm_num,one_pow,one_mul]
  exact hu

theorem B_cap (b : ℕ) (hb : 500 ≤ b) : B b^1000 ≤ (79/50:ℝ)^(303*b) := by
  have hp := pow_le_pow_left₀ (sq_nonneg _) (B_pair b hb) 500
  rw [←pow_mul,←pow_mul,←pow_mul] at hp
  refine hp.trans (pow_le_pow_right₀ (by norm_num) ?_)
  have hn := ncap b hb
  omega

theorem T_cap (b : ℕ) (hb : 500 ≤ b) :
    (T b)⁻¹^1000 ≤ (2*(7/2:ℝ)^2)^1000*(2/7)^(397*b) := by
  have ht : (7/2:ℝ)^(h b)/2 ≤ T b := by
    rw [T,rho,if_neg (by omega)]
    exact le_max_right _ _
  have hi := one_div_le_one_div_of_le (by positivity) ht
  rw [one_div,one_div,inv_div,div_eq_mul_inv,←inv_pow,inv_div] at hi
  have hu := pow_le_pow_left₀ (inv_nonneg.mpr (T_pos b).le) hi 1000
  rw [mul_pow,←pow_mul] at hu
  have hh : 397*b ≤ h b * 1000 + 2000 := by unfold h l;rw [n_eq b hb];omega
  refine hu.trans ?_
  rw [mul_pow,←pow_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/7) (by norm_num) hh
  rw [pow_add] at hp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (2/7)^2000 by positivity)
  rw [mul_right_comm,←mul_pow,show (7/2:ℝ)*(2/7)=1 by norm_num,one_pow,one_mul]
  exact hp

-- Rearrangement is isolated so no large rational is numerically approximated.
theorem regroup (s a f r t : ℝ) (b : ℕ) :
    s^500 * (a^500*(11/16)^(150*b) * (r^(303*b)) * f^(303*b) *
      (t^1000*(2/7)^(397*b))) =
    (s*a*t^2)^500 * ((f*r)^303*(11/16)^150*(2/7)^397)^b := by
  simp only [mul_pow,←pow_mul]
  ring

theorem E_cap (b : ℕ) (hb : 500 ≤ b) :
    E b^500 ≤ (2700*(b:ℝ))^500 * decay^b := by
  have ha := A_cap b hb
  have hc := B_cap b hb
  have hf := F_cap b hb
  have ht := T_cap b hb
  have he (y : ℝ) : 0 ≤ y^1000 := by rw [show 1000=500*2 by decide,pow_mul]; exact sq_nonneg _
  have h1 := mul_le_mul ha hc (he _) (by positivity)
  have h2 := mul_le_mul h1 hf (he _) (by positivity)
  have h3 := mul_le_mul h2 ht (he _) (by positivity)
  rw [E,S,if_neg (by omega),div_eq_mul_inv,mul_pow,←pow_mul,
    show 2*500=1000 by decide,mul_pow (A b*B b*_),mul_pow (A b*B b),mul_pow (A b)]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ (3*(b:ℝ))^500)).trans ?_
  rw [regroup]
  unfold decay
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith [show (0:ℝ) ≤ b by positivity]) _) (by positivity)

theorem large (b : ℕ) (hb : 500 ≤ b) : n b+l b+1 ≤ b ∧ E b < 1 := by
  refine ⟨by rw [n_eq b hb];unfold l;omega, ?_⟩
  have h0 : 0 ≤ decay := by unfold decay;positivity
  have hr : decay ≤ (97/100:ℝ)^500 := CMP.rate.le
  have ht := (E_cap b hb).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h0 hr b) (by positivity))
  rw [←pow_mul,mul_comm 500,pow_mul,←mul_pow] at ht
  exact lt_of_le_of_lt (le_of_pow_le_pow_left₀ (by decide) (by positivity) ht)
    (geometric b hb)

theorem all_loss (b : ℕ) (hb : 2 ≤ b) : n b+l b+1 ≤ b ∧ E b < 1 := by
  by_cases hi : b < 500
  · exact ⟨(finite b hb hi).1, (finite b hb hi).2.trans (by norm_num)⟩
  exact large b (by omega)

theorem all_budget (b : ℕ) (hb : 2 ≤ b) :
    S b * (A b*B b*F (d b) (n b))^2 < T b^2 := by
  have he := (all_loss b hb).2
  have ht := T_pos b
  rw [E,div_pow,←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at he
  exact he
end Audit
