import Caps
import Imports
open Real Finset
noncomputable section
namespace CMP
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 1024

def F (d : ℝ) (p : ℕ) :=
  ∑ i ∈ range (p+1), (d-i)^p/((i.factorial:ℝ)*((p-i).factorial:ℝ))

theorem F_step (d : ℝ) (p : ℕ) (h : (p:ℝ)+1 ≤ d) : F d p ≤ F d (p+1) := by
  unfold F
  rw [sum_range_succ _ (p+1)]
  have he : 0 ≤ (d-↑(p+1 : ℕ))^(p+1) / ((↑(p+1 : ℕ).factorial : ℝ) *
      (↑((p+1)-(p+1)).factorial : ℝ)) := by
    have hx : 0 ≤ d-↑(p+1 : ℕ) := by push_cast;linarith
    positivity
  refine le_add_of_le_of_nonneg (sum_le_sum fun i hi => ?_) he
  have hil : i ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hi' : (i:ℝ) ≤ p := by exact_mod_cast hil
  have h0 : 0 ≤ d-i := by linarith
  rw [Nat.succ_sub hil,Nat.factorial_succ,pow_succ]
  push_cast [Nat.cast_sub hil]
  have hz : 0 < (p:ℝ) - i + 1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hw := mul_le_mul_of_nonneg_left (show (p:ℝ)-i+1 ≤ d-i by linarith)
    (show 0 ≤ (d-i)^p*((i.factorial:ℝ)*((p-i).factorial:ℝ)) by positivity)
  linarith

theorem F_le (d : ℝ) (p k : ℕ) (hpk : p ≤ k) (hk : (k:ℝ) ≤ d) : F d p ≤ F d k := by
  induction k, hpk using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    push_cast at hk
    exact (ih (by linarith)).trans (F_step d n hk)

theorem F_exp (d : ℝ) (p : ℕ) (hp : (p:ℝ) ≤ d) :
    F d p ≤ exp d * (exp (-1)+1)^p := by
  unfold F
  rw [add_pow,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have he : i ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hi' : (i:ℝ) ≤ p := by exact_mod_cast he
  have ht := Real.pow_div_factorial_le_exp (d-i) (show 0 ≤ d-i by linarith) p
  have hz : (p.choose i:ℝ) * i.factorial * (p-i).factorial = p.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial he
  calc
    _ = ((d-i)^p/(p.factorial:ℝ))*(p.choose i:ℝ) := by
      rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity)]
      rw [←hz];ring
    _ ≤ exp (d-i)*(p.choose i:ℝ) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by rw [one_pow,mul_one,←exp_nat_mul,←mul_assoc,←exp_add]; ring_nf

theorem geometric_start : 2700*(500:ℝ)*(97/100:ℝ)^500 < 1 := by
  rw [div_pow,←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast Caps.start

theorem geometric (b : ℕ) (hb : 500 ≤ b) : 2700*(b:ℝ)*(97/100:ℝ)^b < 1 := by
  induction b, hb using Nat.le_induction with
  | base => exact geometric_start
  | succ n hn ih =>
    have hn' : (500:ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ,Nat.cast_succ]
    apply lt_of_le_of_lt _ ih
    have h := mul_le_mul_of_nonneg_right (show ((n:ℝ)+1)*(97/100) ≤ n by linarith)
      (show 0 ≤ (97/100:ℝ)^n by positivity)
    linarith

theorem rate :
    ((93:ℝ)/25*(79/50))^303*(11/16)^150*(2/7)^397 < (97/100)^500 := by
  rw [div_mul_div_comm,div_pow,div_pow,div_pow,div_pow,
    div_mul_div_comm,div_mul_div_comm,div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Caps.rate

end CMP
