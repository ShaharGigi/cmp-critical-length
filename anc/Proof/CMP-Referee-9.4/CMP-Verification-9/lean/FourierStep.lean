import Legendre
import Jacobi
open Complex MeasureTheory intervalIntegral
noncomputable section
namespace CMP6.Fourier
set_option maxHeartbeats 800000

def advance (x : ℝ) (q : ℝ → ℂ) (u : ℝ) := q u + I*x*primitive q u
def phase (n : ℕ) (q : ℝ → ℂ) := I^n*moment n q
def kernel (w u : ℝ) := exp (I*w*u)
def transform (q : ℝ → ℂ) (w : ℝ) := ∫ u in (-1:ℝ)..1, kernel w u * q u

theorem advance_cont {q : ℝ → ℂ} (hq : Continuous q) (x : ℝ) :
    Continuous (advance x q) := hq.add (continuous_const.mul (prim_cont hq))

theorem expansion {q : ℝ → ℂ} (hq : Continuous q) (x : ℝ)
    {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ u in (-1:ℝ)..1, f u*advance x q u) =
      (∫ u in (-1:ℝ)..1, f u*q u)+I*x*(∫ u in (-1:ℝ)..1, f u*primitive q u) := by
  simp_rw [advance,mul_add,mul_left_comm (f _) (I*(x:ℂ))]
  rw [intervalIntegral.integral_add ((hf.mul hq).intervalIntegrable _ _)
    ((continuous_const.mul (hf.mul (prim_cont hq))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

theorem kernel_deriv (w u : ℝ) : HasDerivAt (kernel w) (I*w*kernel w u) u := by
  simpa [kernel,mul_comm (I*(w:ℂ)) (exp _)] using ((deriv_cast u).const_mul (I*w)).cexp

theorem kernel_cont (w : ℝ) : Continuous (kernel w) :=
  continuous_iff_continuousAt.mpr (fun u => (kernel_deriv w u).continuousAt)

theorem primitive_transform {q : ℝ → ℂ} (hq : Continuous q) (h0 : moment 0 q = 0)
    (w : ℝ) : transform q w = -(I*w)*transform (primitive q) w := by
  have hz : primitive q 1 = 0 := by simpa [primitive,moment,P] using h0
  have h := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a:=(-1:ℝ)) (b:=1)
    (u:=kernel w) (u':=fun u => I*w*kernel w u) (v:=primitive q) (v':=q)
    (kernel_cont w).continuousOn (prim_cont hq).continuousOn
    (fun u _ => kernel_deriv w u) (fun u _ => prim_deriv hq u)
    ((continuous_const.mul (kernel_cont w)).intervalIntegrable _ _) (hq.intervalIntegrable _ _)
  have hl : primitive q (-1) = 0 := by simp [primitive]
  dsimp only at h
  rw [hz,hl,mul_zero,mul_zero,sub_zero,zero_sub] at h
  simp_rw [mul_assoc (I*(w:ℂ))] at h
  rw [intervalIntegral.integral_const_mul] at h
  simpa [transform] using h

-- w=c(y+1), x=2c. The identity includes y=-1 without dividing by zero.
theorem multiplier {q : ℝ → ℂ} (hq : Continuous q) (h0 : moment 0 q=0)
    (x w : ℝ) :
    (w:ℂ)*transform (advance x q) w = ((w:ℂ)-x)*transform q w := by
  rw [show transform (advance x q) w = transform q w+I*x*transform (primitive q) w
    from expansion hq x (kernel_cont w),primitive_transform hq h0]
  ring

theorem neighbors {q : ℝ → ℂ} (hq : Continuous q) (n : ℕ) (x : ℝ) :
    (D n:ℂ)*(phase (n+1) (advance x q)-phase (n+1) q) =
      -x*(phase n q+phase (n+2) q) := by
  have h : moment (n+1) (advance x q)=moment (n+1) q+I*x*moment (n+1) (primitive q) :=
    expansion hq x (contP _)
  unfold phase D
  push_cast
  rw [h,←mul_sub,add_sub_cancel_left,pow_add I n 2,I_sq,pow_succ]
  linear_combination -I^n*(x:ℂ)*primitive_moment hq n + (2*(n:ℂ)+3)*I^n*x*moment (n+1) (primitive q)*I_sq

theorem base_case {q : ℝ → ℂ} (hq : Continuous q) (h0 : moment 0 q = 0)
    (h1 : moment 1 q=0) (x : ℝ) : moment 0 (advance x q) = 0 := by
  have hz : primitive q 1 = 0 := by simpa [primitive,moment,P] using h0
  have h := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a:=(-1:ℝ)) (b:=1)
    (u:=P 1) (u':=P 0) (v:=primitive q) (v':=q)
    (contP _).continuousOn (prim_cont hq).continuousOn
    (fun u _ => deriv_cast u) (fun u _ => prim_deriv hq u)
    ((contP _).intervalIntegrable _ _) (hq.intervalIntegrable _ _)
  have hl : primitive q (-1) = 0 := by simp [primitive]
  change moment 1 q = _ - moment 0 (primitive q) at h
  rw [hz,hl,mul_zero,mul_zero,sub_zero,zero_sub,h1] at h
  have hp : moment 0 (primitive q)=0 := by simpa using h.symm
  rw [show moment 0 (advance x q)=moment 0 q+I*x*moment 0 (primitive q) from
    expansion hq x (contP _),hp,h0,mul_zero,add_zero]

theorem truncate {q : ℝ → ℂ} (hq : Continuous q) (x : ℝ) (n : ℕ)
    (h : ∀ j ≤ n+1, moment j q=0) : ∀ j ≤ n, moment j (advance x q)=0 := by
  intro j hj
  cases j with
  | zero => exact base_case hq (h 0 (by omega)) (h 1 (by omega)) x
  | succ j =>
    have hs := neighbors hq j x
    unfold phase at hs
    rw [h j (by omega),h (j+1) (by omega),h (j+2) (by omega)] at hs
    have hd : (D j:ℂ) ≠ 0 := by exact_mod_cast (dp j).ne'
    simpa [hd,I_ne_zero] using hs
end CMP6.Fourier
