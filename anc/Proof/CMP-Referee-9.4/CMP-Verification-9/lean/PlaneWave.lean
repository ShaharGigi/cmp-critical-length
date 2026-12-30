import HermiteMap
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

open CMP6 Filter Topology Set intervalIntegral
theorem u0_sin {y : ℝ} (hy : 0<y) : U 0 y = Real.sin y := by
  let E := fun t => (U 0 t-Real.sin t)^2+(V 0 t-Real.cos t)^2
  have hc (n : ℕ) : Continuous (fun t => sph t n) :=
    (continuous_id'.pow n).mul (continuous_iff_continuousAt.mpr fun t => (F_d n t).continuousAt)
  have hv : Continuous (V 0) :=
    (continuous_const.mul (hc _)).sub (continuous_id'.mul (hc _))
  have he : Continuous E :=
    (((continuous_id'.mul (hc 0)).sub Real.continuous_sin).pow 2).add
      ((hv.sub Real.continuous_cos).pow 2)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 y) : HasDerivAt E 0 t := by
    convert (((U_d 0 t).sub (Real.hasDerivAt_sin t)).pow 2).add
      (((V_d 0 ht.1).sub (Real.hasDerivAt_cos t)).pow 2) using 1
    simp [pot];ring
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) hy he.continuousOn hd
  have h0 : E 0=0 := by
    have hh : sph 0 0=1 := by
      change (0:ℝ)^0*F 0 0=1
      simp [F_zero,odd]
    simp [E,U,V,hh]
  rw [h0,sub_zero,sub_zero] at ht
  have hz := (div_eq_zero_iff.mp ht.symm).resolve_right hy.ne'
  unfold E at hz
  nlinarith [sq_nonneg (V 0 y-Real.cos y)]

theorem kernel_pair (x : ℝ) :
    kernel 1 x = (Real.cos x:ℂ)+(Real.sin x:ℂ)*I ∧
    kernel (-1) x = (Real.cos x:ℂ)-(Real.sin x:ℂ)*I := by
  simp only [kernel,ofReal_cos,ofReal_sin,ofReal_one,ofReal_neg,mul_one,mul_neg,neg_mul]
  rw [mul_comm I (x:ℂ),exp_mul_I,←neg_mul,exp_mul_I,cos_neg,sin_neg,neg_mul,sub_eq_add_neg]
  exact ⟨rfl,rfl⟩

theorem transform_zero {y : ℝ} (hy : 0<y) :
    transform (P 0) y = 2*(sph y 0:ℂ) := by
  have h := trig_factor 0 y 1
  rw [show shifted 0 1=P 0 from leg_zero 0,derivative_one,
    show transform (shifted 0 0) y=0 by simp [transform,shifted,shift,Pev],
    (kernel_pair y).1,(kernel_pair y).2] at h
  have hs : Real.sin y=y*sph y 0 := (u0_sin hy).symm
  simp only [Pev,eval_one,neg_zero,show kernel 1 0=1 by simp [kernel],
    show kernel (-1) 0=1 by simp [kernel],hs,ofReal_mul,ofReal_zero] at h
  apply mul_left_cancel₀ (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hy.ne'))
  linear_combination h

def remP (n : ℕ) (t : ℝ) := P (n+1) t - (t:ℂ)*P n t
theorem rem_deriv (n : ℕ) (t : ℝ) : HasDerivAt (remP n) ((n:ℂ)*P n t) t := by
  convert (hasP (n+1) t).sub ((deriv_cast t).mul (hasP n t)) using 1
  rw [dP];ring

theorem rem_edge (n : ℕ) (t : ℝ) (ht : (t:ℂ)^2=1) : remP n t=0 := by
  rw [remP,edge _ _ ht,edge _ _ ht,pow_succ',sub_self]

theorem trans_rec (n : ℕ) (y : ℝ) :
    (y:ℂ)*deriv (transform (P n)) y=(n:ℂ)*transform (P n) y + I*y*transform (P (n+1)) y := by
  have hr : Continuous (remP n) := (contP _).sub (continuous_ofReal.mul (contP _))
  have h := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a:=(-1:ℝ)) (b:=1)
    (u:=kernel y) (u':=fun t => I*y*kernel y t) (v:=remP n) (v':=fun t => (n:ℂ)*P n t)
    (kernel_cont _).continuousOn hr.continuousOn
    (fun t _ => kernel_deriv _ _) (fun t _ => rem_deriv _ _)
    ((continuous_const.mul (kernel_cont _)).intervalIntegrable _ _)
    ((continuous_const.mul (contP _)).intervalIntegrable _ _)
  dsimp only at h
  rw [rem_edge _ _ (by norm_num),rem_edge _ _ (by norm_num),mul_zero,mul_zero,sub_zero] at h
  have he (t : ℝ) : I*y*kernel y t*remP n t =
      I*y*(kernel y t*P (n+1) t)-(y:ℂ)*freq (P n) 1 y t := by
    simp only [remP,freq,pow_one];ring
  simp_rw [he,mul_left_comm (kernel y _) (n:ℂ)] at h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    ((continuous_const.mul ((kernel_cont _).mul (contP _))).intervalIntegrable _ _)
    ((continuous_const.mul (freq_cont (contP _) _ _)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  rw [←iteratedDeriv_one, transform_jet (contP n)]
  unfold transform
  linear_combination -h
end CMP8
