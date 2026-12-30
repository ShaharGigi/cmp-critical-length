import OscReal
import OscRoots
import OscFive
open Complex Polynomial CMP6.Fourier CMP7 CMP8
open scoped ContDiff
noncomputable section
namespace Osc
set_option maxHeartbeats 1250000


open CMP6 Set
variable {m r : ℕ} {x : ℝ}

/-- Equation (1.3), with the endpoint identified by the ordinary Bessel series. -/
theorem odd_hankel (a b : ℕ) (hb : 1 ≤ b) {L : ℝ}
    (hL : IsLeast {t : ℝ | 0<t ∧ besselJ (a+2*b) t=0} L)
    (hx : |x| ≤ L) :
    0 < (D a (2*b+1) x).re ∧ (D a (2*b+1) x).im = 0 := by
  rw [hL.unique (first_J _)] at hx
  exact odd_interval a b hb hx

theorem even_wave (he : r%2=0) (hr : r ≤ m+1) (hx : 0<x) :
    tau m r x ≠ 0 := by
  apply tauFree (s:=2*m+2-r) (by omega)
  have eh := even_free (m+1-r/2) (r/2) hx
  convert eh using 1 <;> omega

theorem even_hankel (a r : ℕ) (hr : 2 ≤ r) (he : r%2=0) (x : ℝ) :
    0 < (D a r x).re ∧ (D a r x).im = 0 := by
  refine ⟨?_,conj_eq_iff_im.mp (D_real _ _ _)⟩
  suffices 0 < (D a r |x|).re by
    rcases le_total 0 x with h|h
    · rwa [abs_of_nonneg h] at this
    rwa [abs_of_nonpos h,D_neg] at this
  by_contra! hn
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' (abs_nonneg x)
    (f:=fun y => (D a r y).re) (continuous_re.comp (D_cont a r)).continuousOn
    (show (0:ℝ) ∈ Icc (D a r |x|).re (D a r 0).re from ⟨hn,(D0_pos a r).le⟩)
  have h0 : D a r t=0 := Complex.ext hz (conj_eq_iff_im.mp (D_real a r t))
  rcases ht.1.eq_or_lt with h|h
  · exact D0_ne a r (h.symm ▸ h0)
  have hmt : r ≤ a+r-1+1 := by omega
  apply even_wave he hmt h
  rw [exact_identity _ _ hmt,show a+r-1+1-r=a by omega,h0,zero_div,mul_zero]

/-- No transcendence input is needed at any positive zero for these sizes. -/
theorem elementary (hx : 0<x) (hz : besselJ m x=0) (hr : 2 ≤ r) (hm : r ≤ m+1)
    (he : r%2=0 ∨ r≤5) : jetsReal m r x ≠ 0 := by
  have hs := (bessel_zero m hx).mp hz
  have h : tau m r x ≠ 0 := by
    rcases (show r%2=0 ∨ r=3 ∨ r=5 by omega) with he'|he'|he'
    · exact even_wave he' hm hx
    · subst r;exact roots_three (by omega) hx hs
    · subst r;exact roots_five (by omega) hx hs
  rw [tau_real] at h
  exact ofReal_ne_zero.mp h

theorem noncoincidence (HL : HermiteLindemann) (hx : 0<x) (hz : besselJ m x=0)
    (hr : 2 ≤ r) (hm : r ≤ m+1) : jetsReal m r x ≠ 0 := by
  have h := all_positive_roots HL hx ((bessel_zero m hx).mp hz) hr hm
  rw [tau_real] at h
  exact ofReal_ne_zero.mp h

/-- Any hypothetical exception would require a later zero, a large odd
    split and an algebraic argument of the generating function. -/
theorem necessary (hx : 0<x) (hz : besselJ m x=0) (hr : 2 ≤ r) (hm : r ≤ m+1)
    (h : jetsReal m r x=0) :
    xi m < x ∧ r%2=1 ∧ 7 ≤ r ∧ IsAlgebraic ℤ (x:ℂ) := by
  have ht : xi m < x := lt_of_not_ge (fun hu => just_before hr hm hx hu h)
  have he : ¬(r%2=0 ∨ r≤5) := fun hh => elementary hx hz hr hm hh h
  refine ⟨ht,by omega,by omega,?_⟩
  by_contra hn
  apply all_transcendental hx ((bessel_zero m hx).mp hz) hr hm hn
  rw [tau_real,h,ofReal_zero]

end Osc
