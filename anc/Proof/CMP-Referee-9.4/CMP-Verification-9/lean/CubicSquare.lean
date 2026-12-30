import CubicFlux
open Real CMP6 Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace CMP7
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {a : ℕ} (A : Jacobi a H) {x : ℝ} {p : H}

theorem cross (hp : A.L x p=wave A.e a x) (t : ℝ) :
    ⟪wave A.e a t,wave A.e a x⟫ =
    U a t/W a*⟪A.e 0,p⟫+(t-x)*⟪wave A.e a t,A.J p⟫ := by
  have he : A.L x (wave A.e a t)=A.L t (wave A.e a t)+(t-x) • A.J (wave A.e a t) := by
    rw [Jacobi.apply_L,Jacobi.apply_L,sub_smul]
    abel
  rw [←hp,←A.symmetric,he,inner_add_left,A.forced,real_inner_smul_left,real_inner_smul_left,
    A.sym,U]

-- A scalar contact identity. Only the scalar flux and the forcing term
-- are differentiated, never a Hilbert-space series.
def sqFn (x : ℝ) (p : H) (t : ℝ) :=
  flux t a - 2*(U a t/W a*⟪A.e 0,p⟫) + flux x a -
    2*(t-x)*⟪wave A.e a x,A.J p⟫ + (t-x)^2*‖A.J p‖^2

theorem square (hp : A.L x p=wave A.e a x) (t : ℝ) :
    sqFn A x p t = ‖wave A.e a t-wave A.e a x+(t-x) • A.J p‖^2 := by
  rw [sqFn,norm_add_sq_real,norm_sub_sq_real,wave_norm,wave_norm,inner_sub_left,
    real_inner_smul_right,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,cross A hp]
  ring

theorem stationary (hx : 0 < x) (hz : sph x (a+1)=0) (hp : A.L x p=wave A.e a x) :
    ((a:ℝ)+1)/x * flux x a + ⟪wave A.e a x,A.J p⟫ = 0 := by
  have hmin : IsLocalMin (sqFn A x p) x := by
    apply Eventually.of_forall
    intro t
    change sqFn A x p x ≤ sqFn A x p t
    rw [square A hp,square A hp]
    simp only [sub_self,zero_smul,add_zero,norm_zero]
    exact pow_le_pow_left₀ le_rfl (norm_nonneg _) _
  have hD := ((((flux_d hx hz).sub ((((U_d a x).div_const (W a)).mul_const
    ⟪A.e 0,p⟫).const_mul 2)).add_const (flux x a)).sub
    ((((hasDerivAt_id' x).sub_const x).const_mul 2).mul_const ⟪wave A.e a x,A.J p⟫)).add
    ((((hasDerivAt_id' x).sub_const x).pow 2).mul_const (‖A.J p‖^2))
  have hh := hmin.hasDerivAt_eq_zero hD
  have hc := cross A hp x
  rw [real_inner_self_eq_norm_sq,wave_norm,sub_self,zero_mul,add_zero] at hc
  rw [V_eq a hx,show U (a+1) x=0 by simp [U,hz],sub_zero,sub_self] at hh
  norm_num at hh
  rw [hc]
  linear_combination -hh / 2

theorem cubic_value (hx : 0 < x) (hz : sph x (a+1)=0) (hp : A.L x p=wave A.e a x) :
    ⟪A.L x p,p⟫= -(a:ℝ)*flux x a := by
  have h := stationary A hx hz hp
  have hf : flux x a=⟪wave A.e a x,p⟫-x*⟪wave A.e a x,A.J p⟫ := by
    rw [←real_inner_smul_right,←inner_sub_right,←Jacobi.apply_L,hp,real_inner_self_eq_norm_sq,wave_norm]
  rw [hp]
  have hd := congrArg (fun z : ℝ => x*z) h
  dsimp only at hd
  rw [mul_add,←mul_assoc,mul_div_cancel₀ _ hx.ne'] at hd
  linarith
end CMP7
