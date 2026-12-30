import BasisAudit
import Solution
theorem publishedCMP (n : ℕ) : PublishedCMP.statement n :=
  PublishedCMP.extract CMPChallenge.solution n
#print axioms publishedCMP
#print axioms PublishedCMP.boundary
#print axioms PublishedCMP.uniqueThreshold

namespace PublishedCMP
open Set

-- No CMPChallenge predicates in the conclusion. The positive root is
-- specified using the ordinary Bessel series itself.
theorem independentForm (m : ℕ) :
    ∃ L : ℝ, IsLeast {x : ℝ | 0 < x ∧ HasSum (fun k : ℕ =>
      (-1:ℝ)^k * (x/2)^((m:ℝ)+1/2+2*k) /
        (k.factorial * Real.Gamma ((m:ℝ)+1/2+k+1))) 0} L ∧
      ∀ I : Set ℝ, OrdConnected I →
        (¬violation m I ↔ ∀ u ∈ I, ∀ v ∈ I, v-u < L) := by
  obtain ⟨L,hp,hz,hmin,hi⟩ := publishedCMP m
  exact ⟨L, ⟨⟨hp,hz⟩,fun _ h => hmin _ h.1 h.2⟩,
    fun I h => (zeros m I).symm.trans (hi I h)⟩
#print axioms independentForm
end PublishedCMP
