import Bridge
import Mathlib.Data.Complex.ExponentialBounds
open Finset CMP Real
noncomputable section
namespace Audit
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 1024

theorem pairprod (f : ℕ → ℝ) (m : ℕ) (c : ℝ)
    (hf : ∀ i < m, 0 ≤ f i)
    (hc : ∀ i j, i+j+1=m → f i*f j ≤ c) :
    (∏ j ∈ range m, f j)^2 ≤ c^m := by
  rw [sq,←prod_range_reflect f m] -- both factors are now reflected
  nth_rw 1 [prod_range_reflect]
  rw [←prod_mul_distrib]
  have cc : c^m = ∏ _i ∈ range m, c := by rw [prod_const,card_range]
  rw [cc]
  apply prod_le_prod
  · intro i hi
    have i' := mem_range.mp hi
    exact mul_nonneg (hf _ i') (hf _ (by omega))
  intro i hi
  have i' := mem_range.mp hi
  exact hc _ _ (by omega)

theorem lmin (b : ℕ) : 3*(b:ℝ) ≤ 10*l b := by
  exact_mod_cast (show 3*b ≤ 10*l b by unfold l; omega)

theorem g_eq (b : ℕ) : g b = 17*(b:ℝ)/50 := by unfold g u;push_cast;rfl

theorem aff (b : ℕ) (hb : 500 ≤ b) (j : ℕ) :
    af b j = (3*g b+j)/(3*g b+3*j) := by
  rw [af,sig,if_neg (by omega)]
  ring

theorem apos (b : ℕ) (hb : 500 ≤ b) (i : ℕ) : 0 ≤ af b i := by
  rw [aff b hb,g_eq]
  positivity

theorem A_pair (b : ℕ) (hb : 500 ≤ b) :
    A b ^ 2 ≤ (11/16:ℝ)^(l b-1) := by
  have hl : l b - 1 + 1 = l b := by unfold l;omega
  have hg : 0 < g b := by rw [g_eq]; positivity
  have a0 : af b 0 = 1 := by
    rw [aff b hb,Nat.cast_zero,mul_zero,add_zero,div_self (by positivity)]
  rw [A,←hl,prod_range_succ',a0,mul_one]
  apply pairprod _ _ _ (fun i _ => apos b hb _)
  intro i j hij
  have he : (↑(i+1:ℕ):ℝ) + ↑(j+1:ℕ) = l b := by
    exact_mod_cast (show i+1+(j+1) = l b by omega)
  have hu : 45*g b ≤ 51*((↑(i+1:ℕ):ℝ) + ↑(j+1:ℕ)) := by
    rw [he,g_eq];linarith [lmin b]
  rw [aff b hb,aff b hb,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hu hg.le,
    show (0:ℝ) ≤ ↑(i+1:ℕ)*↑(j+1:ℕ) by positivity]

theorem r_eq (b : ℕ) (hb : 500 ≤ b) : R b = 89/100 := by
  unfold R v
  rw [if_neg (by omega),if_neg (by omega)]
  norm_num

theorem n_eq (b : ℕ) (hb : 500 ≤ b) : n b = (17*b*89)/5000 := by
  unfold n w u v
  rw [if_neg (by omega),if_neg (by omega)]

theorem d_formula (b : ℕ) (hb : 500 ≤ b) : 5000*d b = 1513*(b:ℝ) := by
  rw [d_eq,g_eq,r_eq b hb]
  ring

theorem bpos (b : ℕ) (i : ℕ) (hi : i < n b) : 0 ≤ bf b i := by
  have e := (show (i:ℝ) ≤ n b by exact_mod_cast hi.le).trans (nd' b)
  have hv : 0 ≤ R b := by unfold R; positivity
  unfold bf
  exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr e) (by positivity))

theorem B_pair (b : ℕ) (hb : 500 ≤ b) :
    B b ^ 2 ≤ ((79/50:ℝ)^2)^(n b) := by
  have hl : 0 < l b := by unfold l; omega
  rw [B]
  apply pairprod _ _ _ (bpos b)
  intro i j hij
  have hij' : (i:ℝ) + j + 1 = n b := by exact_mod_cast hij
  have hn : 1513*b ≤ 5000*(n b+1) := by rw [n_eq b hb]; omega
  have hn' : 1513*(b:ℝ) ≤ 5000*(n b+1:ℝ) := by exact_mod_cast hn
  have hb' : (500:ℝ) ≤ b := by exact_mod_cast hb
  have hs : bf b i + bf b j ≤ 2*(79/50) := by
    unfold bf
    rw [r_eq b hb]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [d_formula b hb,lmin b]
  have h0 := add_nonneg (bpos b i (by omega)) (bpos b j (by omega))
  have hp := pow_le_pow_left₀ h0 hs 2
  linarith [sq_nonneg (bf b i-bf b j)]

theorem F_pos (b : ℕ) : 0 ≤ F (d b) (n b) := by
  unfold F
  apply sum_nonneg
  intro i hi
  have hi' : i ≤ n b := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hx := sub_nonneg.mpr ((show (i:ℝ) ≤ n b by exact_mod_cast hi').trans (nd' b))
  positivity

theorem ncap (b : ℕ) (hb : 500 ≤ b) : n b*1000 ≤ 303*b := by
  rw [n_eq b hb]
  omega

theorem F_cap (b : ℕ) (hb : 500 ≤ b) :
    F (d b) (n b)^1000 ≤ (93/25:ℝ)^(303*b) := by
  have ht : 1 ≤ exp (-1)+1 := by linarith [exp_pos (-1)]
  have hf := pow_le_pow_left₀ (F_pos b) (F_exp _ _ (nd' b)) 1000
  rw [mul_pow,←exp_nat_mul,←pow_mul] at hf
  refine hf.trans ?_
  calc
    _ ≤ exp ((↑(303*b:ℕ):ℝ)*1) * (exp (-1)+1)^(303*b) := by
      apply mul_le_mul _ (pow_le_pow_right₀ ht (ncap b hb)) (by positivity) (by positivity)
      apply exp_le_exp.mpr
      push_cast
      linarith [d_formula b hb,show 0 ≤ (b:ℝ) by positivity]
    _ = (1+exp 1)^(303*b) := by
      rw [exp_nat_mul,←mul_pow,mul_add,←exp_add,add_neg_cancel,exp_zero,mul_one]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith [exp_one_lt_d9]) _
end Audit
