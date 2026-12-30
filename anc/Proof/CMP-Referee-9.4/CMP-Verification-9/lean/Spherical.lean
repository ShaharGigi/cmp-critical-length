import Imports
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.InnerProductSpace.l2Space
open Filter Topology Real
noncomputable section
namespace CMP6
set_option maxHeartbeats 320000

-- odd n is the real odd double factorial (2n+1)!!.
def odd : ℕ → ℝ
  | 0 => 1
  | n+1 => (2*(n:ℝ)+3)*odd n

theorem odd_next (n : ℕ) : odd (n+1) = (2*(n:ℝ)+3)*odd n := by rw [odd]
theorem odd_pos (n : ℕ) : 0 < odd n := by
  induction n with
  | zero => simp [odd]
  | succ n ih => rw [odd]; positivity

theorem odd_mono : Monotone odd := by
  apply monotone_nat_of_le_succ
  intro i
  rw [odd]
  exact le_mul_of_one_le_left (odd_pos i).le (by linarith [Nat.cast_nonneg (α:=ℝ) i])

theorem odd_fact (n : ℕ) : (n.factorial:ℝ) ≤ odd n := by
  induction n with
  | zero => simp [odd]
  | succ n ih =>
    rw [Nat.factorial_succ,odd]
    push_cast
    exact mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) n]) ih (by positivity) (by positivity)

def coeff (t : ℝ) (n i : ℕ) := ((-t^2/2)^i / i.factorial) / odd (n+i)
def sph (t : ℝ) (n : ℕ) := t^n * ∑' i, coeff t n i
def major (t : ℝ) (i : ℕ) : ℝ := |(-t^2/2)|^i / i.factorial

theorem major_sum (t : ℝ) : Summable (major t) := Real.summable_pow_div_factorial _

theorem coeff_bound (t : ℝ) (k n i : ℕ) (h : k ≤ n+i) :
    |coeff t n i| ≤ major t i/odd k := by
  unfold coeff major
  rw [abs_div,abs_div,abs_pow,abs_of_pos (odd_pos _),abs_of_pos (by positivity : (0:ℝ)< i.factorial)]
  exact div_le_div_of_nonneg_left (by positivity) (odd_pos _) (odd_mono h)

theorem coeff_sum (t : ℝ) (n : ℕ) : Summable (coeff t n) := by
  apply Summable.of_norm_bounded _ ((major_sum t).div_const (odd n))
  intro i
  rw [Real.norm_eq_abs]
  exact coeff_bound _ _ _ _ (by omega)

theorem step (t : ℝ) (n i : ℕ) :
    coeff t n (i+1)-(2*(n:ℝ)+3)*coeff t (n+1) (i+1) =
    -(t^2)*coeff t (n+2) i := by
  unfold coeff
  rw [show n+(i+1)=n+i+1 by omega,show n+1+(i+1)=n+i+1+1 by omega,
    show n+2+i=n+i+1+1 by omega,odd_next (n+i+1),Nat.factorial_succ,pow_succ]
  push_cast
  have hp := odd_pos (n+i+1)
  field_simp
  ring

theorem rec_sph (t : ℝ) (n : ℕ) :
    t*(sph t n+sph t (n+2)) = (2*(n:ℝ)+3)*sph t (n+1) := by
  have hz : coeff t n 0=(2*(n:ℝ)+3)*coeff t (n+1) 0 := by
    simp only [coeff, Nat.add_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,odd_next n]
    have hp := odd_pos n
    field_simp
  have hh := (coeff_sum t n).sub ((coeff_sum t (n+1)).mul_left (2*(n:ℝ)+3))
  have h := hh.tsum_eq_zero_add
  simp only [Pi.sub_apply] at h
  rw [(coeff_sum t n).tsum_sub ((coeff_sum t (n+1)).mul_left _),tsum_mul_left,hz,
    sub_self,zero_add] at h
  simp_rw [step] at h
  rw [tsum_mul_left] at h
  unfold sph
  rw [pow_succ,pow_succ]
  linear_combination t^n*t*h

theorem sph_bound (t : ℝ) (n : ℕ) :
    |sph t n| ≤ (|t|^n/n.factorial)*(∑' i, major t i) := by
  have h := ((coeff_sum t n).abs.tsum_le_tsum (fun i =>
    coeff_bound t n n i (by omega)) ((major_sum t).div_const (odd n)))
  rw [tsum_div_const] at h
  have hc : 0 ≤ ∑' i, major t i := tsum_nonneg fun i => by unfold major;positivity
  rw [sph,abs_mul,abs_pow,div_mul_eq_mul_div,mul_div_assoc]
  have hh := (norm_tsum_le_tsum_norm (coeff_sum t n).norm)
  simp only [Real.norm_eq_abs] at hh

  exact mul_le_mul_of_nonneg_left (hh.trans (h.trans
    (div_le_div_of_nonneg_left hc (by positivity) (odd_fact n)))) (by positivity)

theorem sph_zero (t : ℝ) : Tendsto (sph t) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := (Real.summable_pow_div_factorial |t|).tendsto_atTop_zero.mul_const (∑' i, major t i)
  rw [zero_mul] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => norm_nonneg _)
  intro i
  simp only [Real.norm_eq_abs]; exact sph_bound _ _

theorem adjacent (t : ℝ) (ht : t ≠ 0) (n : ℕ) (hn : sph t n=0) :
    sph t (n+1) ≠ 0 := by
  intro h
  have hz (k : ℕ) (hk : n ≤ k) : sph t k=0 ∧ sph t (k+1)=0 := by
    induction k,hk using Nat.le_induction with
    | base => exact ⟨hn,h⟩
    | succ i _ ih =>
      have hp := rec_sph t i
      rw [ih.1,ih.2,zero_add,mul_zero] at hp
      exact ⟨ih.2,(mul_eq_zero.mp hp).resolve_left ht⟩
  obtain ⟨a,ha⟩ := exists_nat_gt (∑' i, major t (i+1))
  let k := n+a
  have hs := (hz k (by unfold k;omega)).1
  rw [sph] at hs
  have hc := (mul_eq_zero.mp hs).resolve_left (pow_ne_zero k ht)
  rw [(coeff_sum t k).tsum_eq_zero_add] at hc
  have h0 : coeff t k 0=1/odd k := by simp [coeff]
  rw [h0] at hc
  have hm := (summable_nat_add_iff 1).mpr (major_sum t)
  have h1 := (summable_nat_add_iff 1).mpr (coeff_sum t k)
  have hh := h1.abs.tsum_le_tsum (fun i => coeff_bound t (k+1) k (i+1) (by omega))
    (hm.div_const (odd (k+1)))
  rw [tsum_div_const] at hh
  have hu := norm_tsum_le_tsum_norm h1.norm
  simp only [Real.norm_eq_abs] at hu
  have hp := hu.trans hh
  rw [show (∑' i, coeff t k (i+1)) = -(1/odd k) by linarith,abs_neg,
    abs_of_pos (one_div_pos.mpr (odd_pos k)),div_le_div_iff₀ (odd_pos k) (odd_pos _),
    one_mul,odd_next k] at hp
  have he := le_of_mul_le_mul_right hp (odd_pos k)
  unfold k at he
  push_cast at he
  linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) a]
end CMP6
