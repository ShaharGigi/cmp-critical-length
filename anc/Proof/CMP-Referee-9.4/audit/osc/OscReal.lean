import OscSign
import OscExact
open Complex Polynomial CMP6.Fourier CMP7 CMP8
open scoped ContDiff
noncomputable section
namespace Osc
set_option maxHeartbeats 1250000


open CMP6 Matrix

theorem reflect (m : ℕ) (x : ℝ) : phi m (-x) = -phi m x := by
  let f := phi m
  have hm := phi_mem m
  have hh := member_flip hm
  have h : (fun t => f (-t)) + f = 0 := by
    apply killed (member_add hh hm)
    intro j hj
    rw [iteratedDeriv_add (f:=fun t => f (-t)) (g:=f)
      ((member_smooth hh).of_le (ltInf j).le).contDiffAt
      ((member_smooth hm).of_le (ltInf j).le).contDiffAt,
      iteratedDeriv_comp_neg,neg_zero]
    by_cases he : j=2*m+1
    · rw [he,pow_succ,pow_mul]
      norm_num
    rw [show iteratedDeriv j f 0=0 from phi_low m _ (by omega),smul_zero,add_zero]
  exact eq_neg_of_add_eq_zero_left (congrFun h x)

def generator (m : ℕ) (x : ℝ) := x^(m+1)*sph x m
def jetsReal (m r : ℕ) (x : ℝ) : ℝ :=
  (of fun i j : Fin r => iteratedDeriv (i.val+j.val) (generator m) x).det

theorem phi_all (m : ℕ) : phi m = ofRealCLM ∘ generator m := by
  funext x
  change phi m x = (generator m x:ℂ)
  rcases lt_trichotomy 0 x with hx|hx|hx
  · rw [phi_eval _ hx,generator,ofReal_mul,ofReal_pow]
  · subst x
    simpa [generator] using phi_low m 0 (by omega)
  have e : (∑' k, CMP6.coeff (-x) m k) = ∑' k, CMP6.coeff x m k := by
    simp [CMP6.coeff]
  have h := phi_eval m (neg_pos.mpr hx)
  rw [reflect,sph,e] at h
  rw [generator,sph]
  push_cast at h ⊢
  rw [pow_succ,neg_pow,neg_pow] at h
  rw [pow_succ]
  apply neg_injective
  rw [h]
  have hs : (-1:ℂ)^m * (-1:ℂ)^m = 1 := by rw [←mul_pow];simp
  linear_combination -(x:ℂ)^m*x*(x:ℂ)^m*(∑' k, (CMP6.coeff x m k:ℂ))*hs

theorem genC (m : ℕ) : ContDiff ℝ ∞ (generator m) := by
  have h := reCLM.contDiff.comp (member_smooth (phi_mem m))
  rw [phi_all] at h
  convert h using 1

theorem tau_real (m r : ℕ) (x : ℝ) : tau m r x = (jetsReal m r x:ℂ) := by
  change tau m r x = ofRealHom (jetsReal m r x)
  rw [jetsReal,RingHom.map_det,tau,phi_all]
  congr 1
  ext i j
  exact real_derivs ofRealCLM (genC m) _ _

theorem real_dictionary (m r : ℕ) (hr : r ≤ m+1) {x : ℝ} (hx : x ≠ 0) :
    (jetsReal m r x:ℂ) / (constant m r * (x:ℂ)^(r*(2*m+2-r))) =
      D (m+1-r) r x / D (m+1-r) r 0 := by
  rw [←tau_real]
  exact normalized m r hr hx

open Topology Filter
theorem removable (m r : ℕ) (hr : r ≤ m+1) :
    Tendsto (fun x : ℝ => (jetsReal m r x:ℂ) / (constant m r * (x:ℂ)^(r*(2*m+2-r))))
      (𝓝[≠] 0) (𝓝 1) := by
  let a := m+1-r
  have h := ((D_cont a r).div_const (D a r 0)).continuousAt (x:=0)
  rw [ContinuousAt] at h
  simp only [div_self (D0_ne a r)] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  exact (eventually_mem_nhdsWithin).mono fun _ hx => (real_dictionary m r hr hx).symm

theorem just_before {m r : ℕ} (hr : 2 ≤ r) (hm : r ≤ m+1) {x : ℝ}
    (hx : 0<x) (hu : x ≤ xi m) : jetsReal m r x ≠ 0 := by
  intro he
  exact noncollision_first hm hr hx hu (by rw [tau_real,he,ofReal_zero])

theorem first_zero {m r : ℕ} (hr : 2 ≤ r) (hm : r ≤ m+1) :
    jetsReal m r (xi m) ≠ 0 := just_before hr hm (first m).1.1 le_rfl
end Osc
