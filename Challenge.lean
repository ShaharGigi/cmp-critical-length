import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Polynomial.Degree.Definitions

/-!
A specification of the critical length theorem in Mathlib alone.
Inspect this file independently of the CMP project. None of the proof
modules, including the code that defines the finite tests, is imported.
-/

noncomputable section
namespace CMPChallenge

def space (m : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p q : Polynomial ℝ, p.natDegree ≤ m ∧ q.natDegree ≤ m ∧
    ∀ x, f x = p.eval x * Real.cos x + q.eval x * Real.sin x

-- Bounded multiplicity means that every finite choice of distinct nodes
-- and positive vanishing orders has total weight at most 2m+1.
def zeroBound (m : ℕ) (I : Set ℝ) : Prop :=
  ∀ f : ℝ → ℝ, space m f → f ≠ 0 →
    ∀ (s : Finset ℝ) (w : ℝ → ℕ), (∀ t ∈ s, t ∈ I) → (∀ t ∈ s, 0 < w t) →
      (∀ t ∈ s, ∀ j < w t, iteratedDeriv j f t = 0) → ∑ t ∈ s, w t ≤ 2*m+1

def interpolation (m : ℕ) (I : Set ℝ) : Prop :=
  ∀ (s : Finset ℝ) (w : ℝ → ℕ), (∀ t ∈ s, t ∈ I) → (∀ t ∈ s, 0 < w t) →
    (∑ t ∈ s, w t) = 2*m+2 →
    ∀ data : (Σ t : s, Fin (w t.val)) → ℝ,
    ∃! f : ℝ → ℝ, space m f ∧
      ∀ j : (Σ t : s, Fin (w t.val)), iteratedDeriv j.2.val f j.1.val = data j

-- The Bessel series is specified by its actual sum, including convergence.
def term (m : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  (-1:ℝ)^k * (x/2)^((m:ℝ)+1/2+2*k) /
    (k.factorial * Real.Gamma ((m:ℝ)+1/2+k+1))

def length (m : ℕ) : ℝ :=
  sSup {d : ℝ | 0 < d ∧ ∀ a : ℝ, zeroBound m (Set.Icc a (a+d))}

/-- The critical length is the first positive zero of the ordinary Bessel
series of order m + 1/2. No normalization at a nonpositive x is needed. -/
def firstRoot (m : ℕ) : Prop :=
  (∀ x : ℝ, 0 < x → Summable (term m x)) ∧
  IsLeast {x : ℝ | 0 < x ∧ HasSum (term m x) 0} (length m)

/-- Use a contained closed interval to handle open or half-open intervals
at the threshold. The interpolation criterion is stated directly. -/
def intervals (m : ℕ) : Prop :=
  ∀ I : Set ℝ, Set.OrdConnected I →
    (zeroBound m I ↔ ¬∃ a : ℝ, Set.Icc a (a+length m) ⊆ I) ∧
    (interpolation m I ↔ ¬∃ a : ℝ, Set.Icc a (a+length m) ⊆ I)

/-- The extra odd endpoint assertion includes equality. -/
def oddEndpoints (m : ℕ) : Prop :=
  ∀ a b : ℕ, a+b = m → 1 ≤ b → b ≤ a →
    ∀ x : ℝ, 0 < x → x ≤ length m →
      ∀ f : ℝ → ℝ, space m f →
        (∀ j < 2*a+1, iteratedDeriv j f 0 = 0) →
        (∀ j < 2*b+1, iteratedDeriv j f x = 0) → f = 0

/-- Target for Theorem 1.1. The proof is in Solution.lean. -/
def target : Prop := ∀ m : ℕ, firstRoot m ∧ intervals m ∧ oddEndpoints m
end CMPChallenge
