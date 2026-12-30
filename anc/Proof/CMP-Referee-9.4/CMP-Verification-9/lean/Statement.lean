import Unisolvence

/-!
A statement of the interpolation theorem using only Mathlib vocabulary.
The exponent and the Gamma normalization use the ordinary first-kind Bessel
series on the positive real axis. The nodes form a finite set of real numbers.
The datum indexed by (t,j) prescribes the j-th derivative at t.
-/
namespace CMP9

theorem interpolation_theorem (m : ℕ) :
    ∃ L : ℝ,
      IsLeast {x : ℝ | 0 < x ∧
        (x/2)^((m:ℝ)+1/2) *
          (∑' k : ℕ, ((-x^2/4)^k/k.factorial)/Real.Gamma ((m:ℝ)+k+3/2)) = 0} L ∧
      ∀ I : Set ℝ, Set.OrdConnected I →
        ((∀ (s : Finset ℝ) (w : ℝ → ℕ), (∀ t ∈ s, t ∈ I) → (∀ t ∈ s, 0 < w t) →
          (∑ t ∈ s, w t) = 2*m+2 →
          ∀ y : (Σ t : s, Fin (w t.val)) → ℝ,
          ∃! f : ℝ → ℝ,
            (∃ p q : Polynomial ℝ, p.degree < ↑(m+1) ∧ q.degree < ↑(m+1) ∧
              ∀ t : ℝ, f t = p.eval t*Real.cos t + q.eval t*Real.sin t) ∧
            ∀ j : (Σ t : s, Fin (w t.val)), iteratedDeriv j.2.val f j.1.val = y j) ↔
          ¬ ∃ a : ℝ, Set.Icc a (a+L) ⊆ I) :=
  ⟨CMP8.lengthCMP m,(cmp m).1,fun _ h => hermite_criterion m h⟩
end CMP9
