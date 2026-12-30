import HLLindemann
import OscResults
open CMP8
namespace Osc

theorem hermite_lindemann : HermiteLindemann :=
  fun {_} => HL.transcendental_exp

variable {m r : ℕ} {x : ℝ}

theorem positive_root_transcendental (hx : 0 < x) (hz : besselJ m x = 0) :
    Transcendental ℤ (x:ℂ) :=
  root_trans hermite_lindemann hx ((bessel_zero m hx).mp hz)

/-- (1.4) for arbitrary positive zeros, with the transcendence argument discharged. -/
theorem noncoincidence_closed (hx : 0 < x) (hz : besselJ m x = 0)
    (hr : 2 ≤ r) (hm : r ≤ m+1) : jetsReal m r x ≠ 0 :=
  noncoincidence hermite_lindemann hx hz hr hm

/-- A second interface specifies the ordinary Bessel zero by convergence to zero.
It also exposes the conclusion for the interval-integral moment determinant. -/
theorem every_positive_zero (hx : 0 < x) (hz : HasSum (Textbook.term m x) 0)
    (hr : 2 ≤ r) (hm : r ≤ m+1) :
    Transcendental ℤ (x:ℂ) ∧ jetsReal m r x ≠ 0 ∧ D (m+1-r) r x ≠ 0 := by
  have he := (Referee.actual_sum m hx).unique hz
  have h := noncoincidence_closed hx he hr hm
  refine ⟨positive_root_transcendental hx he,h,fun h0 => ?_⟩
  have eq := exact_identity m r hm x
  rw [tau_real,h0,zero_div,mul_zero] at eq
  exact h (Complex.ofReal_eq_zero.mp eq)

end Osc
