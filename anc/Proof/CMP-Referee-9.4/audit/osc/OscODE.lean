import OscExact
open Complex Polynomial CMP6.Fourier CMP7 CMP8
open scoped ContDiff
noncomputable section
namespace Osc
set_option maxHeartbeats 1250000


open CMP6 Filter Topology

theorem phiDeriv (m : ℕ) {x : ℝ} (hx : 0<x) :
    (x:ℂ)*deriv (phi m) x = (2*(m:ℂ)+1)*phi m x - phi (m+1) x := by
  have hd := (((hasDerivAt_id' x).pow (2*m+1)).mul (F_d m x)).ofReal_comp
  have he : phi m =ᶠ[𝓝 x] (fun t : ℝ => (↑(t^(2*m+1)*F m t):ℂ)) := by
    apply (eventually_gt_nhds hx).mono
    intro t ht
    rw [positive_eq m ht]
    simp [weight,regular]
  have h := hd.congr_of_eventuallyEq he
  rw [h.deriv,positive_eq m hx,positive_eq (m+1) hx]
  simp only [regular,weight,Function.comp_apply,ofRealCLM_apply,Nat.add_sub_cancel,
     show 2*(m+1)+1=2*m+1+2 by omega]
  push_cast
  simp only [sub_zero,pow_add,pow_one]
  ring

theorem nextD (m : ℕ) {x : ℝ} (hx : 0<x) :
    deriv (phi (m+1)) x = (x:ℂ)*phi m x := by
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr hx.ne')
  rw [phiDeriv _ hx,phi_eval _ hx,phi_eval _ hx,phi_eval _ hx]
  have e := congrArg Complex.ofReal (rec_sph x m)
  push_cast at e ⊢
  linear_combination -(x:ℂ)^(m+1+1)*e

theorem simple (m : ℕ) {x : ℝ} (hx : 0<x) (hz : sph x m = 0) :
    deriv (phi m) x ≠ 0 := by
  intro he
  have h := phiDeriv m hx
  rw [he,phi_eval m hx,hz,ofReal_zero,mul_zero,mul_zero,mul_zero,zero_sub,
    eq_comm,neg_eq_zero,phi_eval _ hx] at h
  exact (mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr hx.ne'))
    (ofReal_ne_zero.mpr (adjacent _ hx.ne' m hz))) h

theorem recurrence (m j : ℕ) {x : ℝ} (hx : 0<x) :
    (x:ℂ)*iteratedDeriv (j+2) (phi m) x =
      (2*(m:ℂ)-j)*iteratedDeriv (j+1) (phi m) x - iteratedDeriv j (lin 0 (phi m)) x := by
  have he : lin 0 (deriv (phi m)) =ᶠ[𝓝 x]
      (2*(m:ℂ)+1) • phi m - phi (m+1) := by
    apply (eventually_gt_nhds hx).mono
    intro t ht
    simpa only [lin,ofReal_zero,sub_zero,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using phiDeriv m ht
  have hk : deriv (phi (m+1)) =ᶠ[𝓝 x] lin 0 (phi m) := by
    apply (eventually_gt_nhds hx).mono
    intro t ht
    simpa only [lin,ofReal_zero,sub_zero] using nextD m ht
  have h := he.iteratedDeriv_eq (j+1)
  have hc := member_smooth (phi_mem m)
  have hp := member_smooth (phi_mem (m+1))
  rw [d_lin _ (member_smooth (memberD (phi_mem m))),ofReal_zero,sub_zero,
    ←iteratedDeriv_succ',←iteratedDeriv_succ',iteratedDeriv_sub (f:=(2*(m:ℂ)+1) • phi m)
      ((hc.const_smul (2*(m:ℂ)+1)).of_le (ltInf (j+1)).le).contDiffAt
      (hp.of_le (ltInf (j+1)).le).contDiffAt,d_scale hc,
      iteratedDeriv_succ' (f:=phi (m+1)),hk.iteratedDeriv_eq] at h
  linear_combination h

theorem jetR (m k : ℕ) {x : ℝ} (hx : 0<x) :
    (x:ℂ)*iteratedDeriv (k+3) (phi m) x =
      (2*(m:ℂ)-(k+1))*iteratedDeriv (k+2) (phi m) x -
        ((x:ℂ)*iteratedDeriv (k+1) (phi m) x + (k+1:ℂ)*iteratedDeriv k (phi m) x) := by
  have h := recurrence m (k+1) hx
  rw [d_lin 0 (member_smooth (phi_mem m)),ofReal_zero,sub_zero,Nat.cast_succ] at h
  exact h
end Osc
