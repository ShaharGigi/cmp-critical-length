import PlaneWave
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

open CMP6 Filter Topology
variable {y : ℝ}

theorem trans_bessel (n : ℕ) (hy : 0<y) :
    transform (P n) y = 2*I^n*(sph y n:ℂ) := by
  induction n generalizing y with
  | zero => simpa using transform_zero hy
  | succ n ih =>
    have hp := (t_smooth (contP n)).differentiable (by simp) y
    have he := ((U_d n y).ofReal_comp.const_mul (2*I^n)).congr_of_eventuallyEq
      (f₁:=fun t : ℝ => (t:ℂ)*transform (P n) t)
      ((eventually_gt_nhds hy).mono (fun t ht => by
        dsimp only;rw [ih ht,U,ofReal_mul];ring))
    have hd := ((deriv_cast y).mul hp.hasDerivAt).unique he
    rw [trans_rec,ih hy,V] at hd
    push_cast at hd
    rw [pow_succ]
    apply mul_left_cancel₀ (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hy.ne'))
    linear_combination hd - 2*I^n*y*(sph y (n+1):ℂ)*I_sq

theorem dzero (n : ℕ) (f : Fn) (hf : ContDiff ℝ ∞ f) :
    iteratedDeriv (n+1) (lin 0 f) 0=(n+1:ℂ)*iteratedDeriv n f 0 := by
  rw [d_lin _ hf,sub_self,zero_mul,zero_add]

theorem d_scale {f : Fn} (h : ContDiff ℝ ∞ f) (c : ℂ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (c • f) t = c * iteratedDeriv n f t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,funext ih,iteratedDeriv_succ]
    exact (((h.differentiable_iteratedDeriv n (ltInf n)) t).hasDerivAt.const_mul c).deriv

theorem jet_rec (n j : ℕ) :
    ((j+1:ℂ)-n)*iteratedDeriv (j+1) (transform (P n)) 0 =
      I*(j+1:ℂ)*iteratedDeriv j (transform (P (n+1))) 0 := by
  let f := transform (P n)
  let g := transform (P (n+1))
  have hf : ContDiff ℝ ∞ f := t_smooth (contP _)
  have hg : ContDiff ℝ ∞ g := t_smooth (contP _)
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  have hx : lin 0 (deriv f)=(n:ℂ) • f + I • lin 0 g := by
    funext t
    simp only [lin,ofReal_zero,sub_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,f,g]
    rw [trans_rec];ring
  have hl : ContDiff ℝ ∞ (lin 0 g) :=
    (ofRealCLM.contDiff.sub contDiff_const).mul hg
  have h := dzero j (deriv f) hd
  have hh := (ltInf (j+1)).le
  rw [hx,iteratedDeriv_add (f:=(n:ℂ) • f) (g:=I • lin 0 g) ((hf.const_smul (n:ℂ)).of_le hh).contDiffAt
    ((hl.const_smul I).of_le hh).contDiffAt,
    d_scale hf,d_scale hl,
    dzero j g hg,← iteratedDeriv_succ'] at h
  unfold f g at h
  linear_combination -h

theorem pure_vanish (m : ℕ) : vanish m 0 (transform (P m)) := by
  intro j hj
  induction j generalizing m with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      simpa [transform,kernel,P,moment] using avgP m
  | succ j ih =>
    have h := jet_rec m j
    rw [ih (m+1) (by omega),mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr
      (by exact_mod_cast (show j+1 ≠ m by omega)))
end CMP8
