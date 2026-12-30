import Challenge
import Mathlib.Tactic.Linarith

/- Independent audit of the implication to CMP section 4, using Definition 1.
   Only the specification is imported from the project. -/
namespace PublishedCMP
open CMPChallenge Set

-- An interval fails the geometric test iff two of its points are at least L apart.
def short (I : Set ℝ) (L : ℝ) := ∀ u ∈ I, ∀ v ∈ I, v - u < L

theorem geometry {I : Set ℝ} (hI : OrdConnected I) {L : ℝ} (hp : 0 < L) :
    (¬∃ a : ℝ, Icc a (a+L) ⊆ I) ↔ short I L := by
  constructor
  · intro h u hu v hv
    by_contra! hle
    exact h ⟨u, fun t ht => hI.out hu hv ⟨ht.1, ht.2.trans (by linarith)⟩⟩
  · rintro h ⟨a, ha⟩
    have e := h a (ha ⟨le_rfl, by linarith⟩) (a+L) (ha ⟨by linarith, le_rfl⟩)
    linarith

-- A direct threshold formulation. No length, sSup, odd split or interpolation here.
def statement (m : ℕ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ HasSum (term m L) 0 ∧
    (∀ y : ℝ, 0 < y → HasSum (term m y) 0 → L ≤ y) ∧
    ∀ I : Set ℝ, OrdConnected I → (zeroBound m I ↔ short I L)

theorem extract (h : target) (m : ℕ) : statement m := by
  obtain ⟨⟨_, ⟨⟨hp,hz⟩, hmin⟩⟩, hi, _⟩ := h m
  exact ⟨length m, hp, hz, fun _ hy he => hmin ⟨hy,he⟩,
    fun I hI => ((hi I hI).1).trans (geometry hI hp)⟩

theorem closed {a b L : ℝ} (hp : 0 < L) :
    short (Icc a b) L ↔ b - a < L := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · exact h a ⟨le_rfl,hab⟩ b ⟨hab,le_rfl⟩
    · linarith
  · intro h u hu v hv
    exact lt_of_le_of_lt (sub_le_sub hv.2 hu.1) h

theorem boundary (a L : ℝ) (hp : 0 < L) :
    (¬short (Icc a (a+L)) L) ∧ short (Ioc a (a+L)) L ∧
    short (Ico a (a+L)) L ∧ short (Ioo a (a+L)) L := by
  refine ⟨fun h => ?_, ?_, ?_, ?_⟩
  · have e := (closed hp).mp h
    linarith
  · intro u hu v hv
    linarith [hu.1, hv.2]
  · intro u hu v hv
    linarith [hu.1, hv.2]
  · intro u hu v hv
    linarith [hu.1, hv.2]

theorem uniqueThreshold (m : ℕ) {L K : ℝ} (hl : 0 < L) (hk : 0 < K)
    (p : ∀ I : Set ℝ, OrdConnected I → (zeroBound m I ↔ short I L))
    (q : ∀ I : Set ℝ, OrdConnected I → (zeroBound m I ↔ short I K)) : L = K := by
  apply le_antisymm
  · by_contra! e
    exact (boundary 0 K hk).1 ((q _ ordConnected_Icc).mp
      ((p _ ordConnected_Icc).mpr ((closed hl).mpr (by linarith))))
  · by_contra! e
    exact (boundary 0 L hl).1 ((p _ ordConnected_Icc).mp
      ((q _ ordConnected_Icc).mpr ((closed hk).mpr (by linarith))))
end PublishedCMP
