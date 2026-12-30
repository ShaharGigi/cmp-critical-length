import Spherical
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
open Real Filter Topology Set CMP6
noncomputable section
namespace CMP7
set_option maxHeartbeats 900000

def F (n : ℕ) (t : ℝ) := ∑' i, coeff t n i
def U (n : ℕ) (t : ℝ) := t*sph t n
def V (n : ℕ) (t : ℝ) := ((n:ℝ)+1)*sph t n - t*sph t (n+1)
def pot (n : ℕ) (t : ℝ) := 1-(n:ℝ)*(n+1)/t^2

theorem series_d (n i : ℕ) (t : ℝ) :
    HasDerivAt (fun x => coeff x n (i+1)) (-t*coeff t (n+1) i) t := by
  have hh := ((((((hasDerivAt_id' t).pow 2).neg).div_const 2).pow (i+1)).div_const
    ((i+1).factorial:ℝ)).div_const (odd (n+(i+1)))
  unfold coeff
  convert hh using 1
  simp only [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,show n+1+i=n+(i+1) by omega]
  have ho := odd_pos (n+(i+1))
  field_simp
  ring

theorem F_d (n : ℕ) (t : ℝ) : HasDerivAt (F n) (-t*F (n+1) t) t := by
  let c := |t|+1
  have hc : 0 < c := by unfold c;positivity
  have ht : t ∈ Ioo (-c) c := abs_lt.mp (by unfold c;linarith)
  have bd (i : ℕ) (y : ℝ) (hy : y ∈ Ioo (-c) c) :
      ‖-y*coeff y (n+1) i‖ ≤ c * (major c i/odd (n+1)) := by
    rw [Real.norm_eq_abs,abs_mul,abs_neg]
    have hl := (abs_lt.mpr hy).le
    apply mul_le_mul hl _ (abs_nonneg _) hc.le
    refine (coeff_bound y (n+1) (n+1) i (by omega)).trans ?_
    apply div_le_div_of_nonneg_right _ (odd_pos _).le
    unfold major
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_div,abs_div,abs_neg,abs_neg,abs_pow,abs_pow,abs_of_pos hc]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hl _) (by positivity)
  have hh := hasDerivAt_tsum_of_isPreconnected
    (g:=fun i x => coeff x n (i+1)) (g':=fun i x => -x*coeff x (n+1) i)
    (((major_sum c).div_const (odd (n+1))).mul_left c) isOpen_Ioo isPreconnected_Ioo
    (fun i x _ => series_d n i x) bd ht ((summable_nat_add_iff 1).mpr (coeff_sum t n)) ht
  rw [tsum_mul_left] at hh
  have eq : F n = fun x => 1/odd n + ∑' i, coeff x n (i+1) := by
    funext x;rw [F,(coeff_sum x n).tsum_eq_zero_add];simp [coeff]
  rw [eq]
  exact hh.const_add _

theorem U_d (n : ℕ) (t : ℝ) : HasDerivAt (U n) (V n t) t := by
  have hh := ((hasDerivAt_id' t).pow (n+1)).mul (F_d n t)
  have he : U n = fun x => x^(n+1)*F n x := by
    funext x;rw [U,sph,pow_succ',mul_assoc];rfl
  rw [he]
  convert hh using 1
  simp only [V,sph,F,Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
  ring

theorem V_eq (n : ℕ) {t : ℝ} (ht : 0 < t) :
    V n t=((n:ℝ)+1)/t*U n t-U (n+1) t := by
  rw [V,U,U];field_simp;ring
theorem V_next (n : ℕ) {t : ℝ} (ht : 0 < t) :
    V (n+1) t=U n t-((n:ℝ)+1)/t*U (n+1) t := by
  rw [V,U,U,Nat.cast_succ,←mul_assoc,div_mul_cancel₀ _ ht.ne']
  linear_combination -(rec_sph t n)

theorem V_d (n : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (V n) (-pot n t*U n t) t := by
  have hv := ((((hasDerivAt_const t ((n:ℝ)+1)).div (hasDerivAt_id' t)) ht.ne').mul (U_d n t)).sub (U_d (n+1) t)
  have he : V n =ᶠ[𝓝 t] (fun x => ((n:ℝ)+1)/x*U n x-U (n+1) x) :=
    (eventually_gt_nhds ht).mono fun x hx => V_eq n hx
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hv using 1
  rw [V_eq _ ht,V_next _ ht,pot]
  field_simp;ring
end CMP7
