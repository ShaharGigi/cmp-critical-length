import OscPolynomial
import Mathlib.RingTheory.Algebraic.Integral
open Complex Polynomial CMP6.Fourier CMP7 CMP8
open scoped ContDiff
noncomputable section
namespace Osc
set_option maxHeartbeats 1250000


open CMP6 Filter Topology
variable {m r : ℕ} {x : ℝ}

/-- The exact type of Complex.transcendental_exp in later Mathlib. -/
def HermiteLindemann : Prop :=
  ∀ {a : ℂ}, a ≠ 0 → IsAlgebraic ℤ a → Transcendental ℤ (Complex.exp a)

theorem ratio_alg (hx : 0<x) (ha : IsAlgebraic ℤ (x:ℂ)) (d : ℂ) (m : ℕ)
    (hu : IsAlgebraic ℤ ((U m x:ℂ)/d)) (hv : IsAlgebraic ℤ ((V m x:ℂ)/d)) :
    IsAlgebraic ℤ ((U 0 x:ℂ)/d) ∧ IsAlgebraic ℤ ((V 0 x:ℂ)/d) := by
  induction m with
  | zero => exact ⟨hu,hv⟩
  | succ m ih =>
    have hh : IsAlgebraic ℤ (((m:ℂ)+1)/(x:ℂ)) := by
      rw [div_eq_mul_inv]
      exact ((isAlgebraic_nat m).add isAlgebraic_one).mul (IsAlgebraic.inv_iff.mpr ha)
    have hu' : IsAlgebraic ℤ ((U m x:ℂ)/d) := by
      have he := hv.add (hh.mul hu)
      rw [V_next _ hx] at he
      push_cast at he
      convert he using 1
      ring
    apply ih hu'
    rw [V_eq _ hx]
    push_cast
    convert (hh.mul hu').sub hu using 1
    ring

theorem root_trans (HL : HermiteLindemann) (hx : 0<x) (hz : sph x m=0) :
    Transcendental ℤ (x:ℂ) := by
  intro ha
  let d := (V m x:ℂ)
  have hd : d ≠ 0 := by
    apply ofReal_ne_zero.mpr
    rw [V,hz,mul_zero,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hx.ne' (adjacent _ hx.ne' m hz))
  have h0 : IsAlgebraic ℤ ((U m x:ℂ)/d) := by
    rw [U,hz,mul_zero,ofReal_zero,zero_div]
    exact isAlgebraic_zero
  have h1 : IsAlgebraic ℤ ((V m x:ℂ)/d) := by
    change IsAlgebraic ℤ (d/d)
    rw [div_self hd]; exact isAlgebraic_one
  obtain ⟨hu,hv⟩ := ratio_alg hx ha d m h0 h1
  have hc : V 0 x = Real.cos x := by
    have he : U 0 =ᶠ[𝓝 x] Real.sin := (eventually_gt_nhds hx).mono (fun _ ht => u0_sin ht)
    exact (U_d 0 x).unique ((Real.hasDerivAt_sin x).congr_of_eventuallyEq he)
  rw [hc] at hv
  rw [u0_sin hx] at hu
  have hi : IsAlgebraic ℤ I := by
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [I_sq];exact isAlgebraic_one.neg
  have hp : IsAlgebraic ℤ (kernel 1 x/d) := by
    rw [(kernel_pair x).1]
    convert hv.add (hu.mul hi) using 1
    ring
  have hn : IsAlgebraic ℤ (kernel (-1) x/d) := by
    rw [(kernel_pair x).2]
    convert hv.sub (hu.mul hi) using 1
    ring
  let w : ℂ := I*x+I*x
  have hw : w ≠ 0 := by
    rw [show w = 2*(I*x) by dsimp [w];ring]
    exact mul_ne_zero (by norm_num) (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx.ne'))
  apply HL hw ((hi.mul ha).add (hi.mul ha))
  have he : Complex.exp w = (kernel 1 x/d)*(kernel (-1) x/d)⁻¹ := by
    simp only [kernel,ofReal_one,ofReal_neg,mul_one,mul_neg,exp_neg,w,exp_add]
    field_simp
    rw [mul_assoc,←exp_add,add_neg_cancel,exp_zero,mul_one]
  rw [he]
  exact hp.mul (IsAlgebraic.inv_iff.mpr hn)

theorem all_transcendental (hx : 0<x) (hz : sph x m=0) (hr : 2 ≤ r)
    (hm : r ≤ m+1) (ht : Transcendental ℤ (x:ℂ)) :
    tau m r x ≠ 0 :=
  tau_of_value hx hz (fun he => ht ⟨_,det_nonzero hr hm,he⟩)

theorem all_positive_roots (HL : HermiteLindemann) (hx : 0<x) (hz : sph x m=0)
    (hr : 2 ≤ r) (hm : r ≤ m+1) : tau m r x ≠ 0 :=
  all_transcendental hx hz hr hm (root_trans HL hx hz)
end Osc
