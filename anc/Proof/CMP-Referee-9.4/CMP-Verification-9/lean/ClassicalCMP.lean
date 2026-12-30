import FiniteGeometry
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

open CMP6
def besselTerm (m : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  ((-x^2/4)^k/k.factorial)/Real.Gamma ((m:ℝ)+k+3/2)

-- The ordinary Bessel J series of index m+1/2 on the positive real axis.
def besselJ (m : ℕ) (x : ℝ) : ℝ :=
  (x/2)^((m:ℝ)+1/2) * ∑' k, besselTerm m x k

theorem gamma_half (n : ℕ) :
    Real.Gamma ((n:ℝ)+3/2) = odd n * Real.Gamma (1/2)/2^(n+1) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_add,show (3:ℝ)/2=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),odd]
    ring
  | succ n ih =>
    rw [Nat.cast_succ,add_right_comm,Real.Gamma_add_one (by positivity),ih,odd_next,pow_succ]
    ring

theorem bessel_term (m k : ℕ) (x : ℝ) :
    besselTerm m x k = (2^(m+1)/Real.Gamma (1/2))*CMP6.coeff x m k := by
  have hg := Real.Gamma_pos_of_pos (show (0:ℝ)<1/2 by norm_num)
  have ho := odd_pos (m+k)
  rw [besselTerm,←Nat.cast_add,gamma_half,CMP6.coeff,
    show -x^2/4=(-x^2/2)/2 by ring,div_pow,
    show m+k+1=m+1+k by omega,pow_add]
  field_simp;ring

theorem bessel_summable (m : ℕ) (x : ℝ) : Summable (besselTerm m x) := by
  simp_rw [show besselTerm m x = fun k => (2^(m+1)/Real.Gamma (1/2))*CMP6.coeff x m k
    from funext fun k => bessel_term m k x]
  exact (coeff_sum x m).mul_left _

theorem bessel_zero (m : ℕ) {x : ℝ} (hx : 0<x) :
    besselJ m x=0 ↔ sph x m=0 := by
  have h1 := (Real.Gamma_pos_of_pos (show (0:ℝ)<1/2 by norm_num)).ne'
  have h2 := (Real.rpow_pos_of_pos (show (0:ℝ)<x/2 by positivity) ((m:ℝ)+1/2)).ne'
  rw [besselJ,sph,show besselTerm m x = fun k => (2^(m+1)/Real.Gamma (1/2))*CMP6.coeff x m k
    from funext fun k => bessel_term m k x,tsum_mul_left]
  simp only [mul_eq_zero,h2,false_or,_root_.div_eq_zero_iff,h1,pow_eq_zero_iff',hx.ne',and_false,
    false_and,OfNat.ofNat_ne_zero,or_self]

theorem first_J (m : ℕ) : IsLeast {t | 0<t ∧ besselJ m t=0} (xi m) :=
  ⟨⟨(first m).1.1,(bessel_zero m (first m).1.1).mpr (first m).1.2⟩,
   fun _ ht => (first m).2 ⟨ht.1,(bessel_zero _ ht.1).mp ht.2⟩⟩

def Conclusion (m : ℕ) : Prop :=
  IsLeast {t | 0<t ∧ besselJ m t=0} (lengthCMP m) ∧
    ∀ L : ℝ, GoodLength m L ↔ 0<L ∧ L<lengthCMP m

theorem conclusion {m : ℕ} (h : Admissible m) : Conclusion m := by
  rw [Conclusion,trig_cmp h]
  exact ⟨first_J m,length_set h⟩

theorem cmp_range (m : ℕ) (hm : m ≤ 3 ∨ 153 ≤ m) : Conclusion m := by
  rcases hm with h|h
  · exact conclusion (auto_range _ (.inl h))
  exact conclusion (range153 _ h)

theorem cmp_reduction (h : Remaining) (m : ℕ) : Conclusion m :=
  conclusion (from_remaining h m)
end CMP8
