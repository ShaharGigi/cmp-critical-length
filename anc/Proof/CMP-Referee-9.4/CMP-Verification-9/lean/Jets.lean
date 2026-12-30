import Geometry
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
open Complex MeasureTheory Filter intervalIntegral
noncomputable section
namespace CMP6.Fourier
set_option maxHeartbeats 850000

def mulU (q : ℝ → ℂ) (n : ℕ) (u : ℝ) := (u:ℂ)^n*q u
def freq (q : ℝ → ℂ) (n : ℕ) (w u : ℝ) := kernel w u * ((I*(u:ℂ))^n*q u)

theorem freq_cont {q : ℝ → ℂ} (hq : Continuous q) (n : ℕ) (w : ℝ) : Continuous (freq q n w) :=
  (kernel_cont w).mul (((continuous_const.mul continuous_ofReal).pow n).mul hq)

theorem freq_step {q : ℝ → ℂ} (hq : Continuous q) (n : ℕ) (w : ℝ) :
    HasDerivAt (fun z => ∫ u in (-1:ℝ)..1, freq q n z u)
      (∫ u in (-1:ℝ)..1, freq q (n+1) w u) w := by
  have hm : Continuous (fun u : ℝ => ‖(I*(u:ℂ))^(n+1)*q u‖) :=
    (((continuous_const.mul continuous_ofReal).pow _).mul hq).norm
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=freq q n) (F':=freq q (n+1)) (x₀:=w)
    (bound:=fun u => ‖(I*(u:ℂ))^(n+1)*q u‖) zero_lt_one
    (Eventually.of_forall fun z => (freq_cont hq n z).aestronglyMeasurable)
    ((freq_cont hq n w).intervalIntegrable _ _) (freq_cont hq (n+1) w).aestronglyMeasurable
    ?_ (hm.intervalIntegrable _ _) ?_).2
  · apply Eventually.of_forall
    intro u _ z _
    rw [freq,norm_mul,kernel,norm_exp]
    simp
  apply Eventually.of_forall
  intro u _ z _
  have he : HasDerivAt (fun y : ℝ => kernel y u) (kernel z u*(I*u)) z := by
    simpa [kernel,mul_assoc] using (((deriv_cast z).const_mul I).mul_const (u:ℂ)).cexp
  have hh := he.mul_const ((I*(u:ℂ))^n*q u)
  rw [freq]
  convert hh using 1
  rw [pow_succ]
  ring

theorem transform_jet {q : ℝ → ℂ} (hq : Continuous q) (n : ℕ) (w : ℝ) :
    iteratedDeriv n (transform q) w=∫ u in (-1:ℝ)..1, freq q n w u := by
  induction n generalizing w with
  | zero => simp [transform,freq]
  | succ n ih =>
    rw [iteratedDeriv_succ,funext ih]
    exact (freq_step hq n w).deriv

theorem zero_jet {q : ℝ → ℂ} (hq : Continuous q) (n : ℕ)
    (h : iteratedDeriv n (transform q) 0 = 0) :
    (∫ u in (-1:ℝ)..1, mulU q n u)=0 := by
  rw [transform_jet hq] at h
  simp only [freq,kernel,ofReal_zero,mul_zero,zero_mul,exp_zero,one_mul,mul_pow,mul_assoc] at h
  rw [intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ I_ne_zero)

theorem jet_moments {q : ℝ → ℂ} (hq : Continuous q) (m : ℕ)
    (h : ∀ i ≤ m, iteratedDeriv i (transform q) 0=0) : ∀ n ≤ m, moment n q = 0 := by
  have hc (n : ℕ) : Continuous (mulU q n) := (continuous_ofReal.pow n).mul hq
  have aux (n i : ℕ) (hi : i+n ≤ m) : moment n (mulU q i)=0 := by
    induction n using Nat.twoStepInduction generalizing i with
    | zero => simpa [moment,P] using zero_jet hq i (h i (by omega))
    | one =>
      have hw := zero_jet hq (i+1) (h _ hi)
      simpa [mulU,moment,P,pow_succ',mul_assoc] using hw
    | more n h0 h1 =>
      have he (u : ℝ) : P (n+2) u * mulU q i u =
          ((2*(n:ℂ)+3)/(n+2:ℂ))*(P (n+1) u*mulU q (i+1) u) -
          ((n+1:ℂ)/(n+2:ℂ))*(P n u*mulU q i u) := by
        rw [P];unfold mulU
        rw [pow_succ]
        ring
      unfold moment
      simp_rw [he]
      rw [intervalIntegral.integral_sub
        ((continuous_const.mul ((contP _).mul (hc _))).intervalIntegrable _ _)
        ((continuous_const.mul ((contP _).mul (hc _))).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
      change _*moment (n+1) (mulU q (i+1)) - _*moment n (mulU q i)=0
      rw [h0 i (by omega),h1 (i+1) (by omega),mul_zero,mul_zero,sub_zero]
  intro n hn
  have he : mulU q 0=q := by funext u;simp [mulU]
  simpa only [he] using aux n 0 (by omega)
end CMP6.Fourier
