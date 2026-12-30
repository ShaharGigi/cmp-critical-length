import OscResults
open Complex Polynomial CMP6.Fourier CMP7 CMP8 Set
noncomputable section
namespace Osc
set_option maxHeartbeats 1250000

/-- A finite set covering all potential coincidences in one degree.
    The list uses only the integer polynomials, without Bessel evaluation. -/
def candidates (m : ℕ) : Set ℝ :=
  ⋃ r ∈ Icc 7 (m+1), {x : ℝ | r%2=1 ∧ ((symbolic m r).det.map (algebraMap ℤ ℝ)).IsRoot x}

theorem finite_candidates (m : ℕ) : (candidates m).Finite := by
  refine (finite_Icc 7 (m+1)).biUnion (fun r hr => ?_)
  have hn := det_nonzero (m:=m) (r:=r) (le_trans (by decide : 2 ≤ 7) hr.1) hr.2
  have hn' : (symbolic m r).det.map (algebraMap ℤ ℝ) ≠ 0 := by
    exact (Polynomial.map_ne_zero_iff (show Function.Injective (algebraMap ℤ ℝ) from Int.cast_injective)).mpr hn
  exact (finite_setOf_isRoot hn').subset (fun _ h => h.2)

theorem candidate {m r : ℕ} {x : ℝ} (hx : 0<x) (hz : besselJ m x=0)
    (hr : 2 ≤ r) (hm : r ≤ m+1) (h : jetsReal m r x=0) : x ∈ candidates m := by
  obtain ⟨_,he,hr',_⟩ := necessary hx hz hr hm h
  refine mem_biUnion ⟨hr',hm⟩ ⟨he,?_⟩
  have heq : val x (symbolic m r).det = 0 := by
    by_contra hn
    exact tau_of_value hx ((bessel_zero m hx).mp hz) hn (by rw [tau_real,h,ofReal_zero])
  rw [IsRoot,eval_map]
  apply Complex.ofReal_injective
  rw [ofReal_zero]
  change ofRealHom _ = _
  rw [hom_eval₂]
  simpa [val,aeval_def] using heq

theorem eventual (m : ℕ) : ∃ L : ℝ, ∀ x : ℝ, L < x → 0 < x → besselJ m x=0 →
    ∀ r : ℕ, 2 ≤ r → r ≤ m+1 → jetsReal m r x ≠ 0 := by
  obtain ⟨L,hL⟩ := (finite_candidates m).bddAbove
  exact ⟨L,fun _ hx hp hz _ hr hm h => hx.not_le (hL (candidate hp hz hr hm h))⟩

end Osc
