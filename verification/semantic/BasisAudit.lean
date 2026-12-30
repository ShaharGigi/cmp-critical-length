import PublishedCMP
import Mathlib.Algebra.Polynomial.Eval.Degree
namespace PublishedCMP
open Polynomial CMPChallenge Set
def expansion (m : ℕ) (c : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ Finset.range (m+1), c i * x^i

private theorem represent (m : ℕ) (c : ℕ → ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ ∀ x, p.eval x = expansion m c x := by
  induction m with
  | zero => exact ⟨C (c 0), by simp, by simp [expansion]⟩
  | succ m ih =>
    obtain ⟨p,hp,he⟩ := ih
    refine ⟨p + C (c (m+1)) * X^(m+1), (natDegree_add_le _ _).trans
      (max_le (Nat.le_succ_of_le hp) (natDegree_C_mul_X_pow_le _ _)), ?_⟩
    intro x
    rw [eval_add,he,eval_mul,eval_C,eval_pow,eval_X]
    exact (Finset.sum_range_succ (fun i => c i * x^i) (m+1)).symm

def basisSpace (m : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ c d : ℕ → ℝ, ∀ x, f x = expansion m c x * Real.cos x + expansion m d x * Real.sin x

theorem basis (m : ℕ) (f : ℝ → ℝ) : space m f ↔ basisSpace m f := by
  constructor
  · rintro ⟨p,q,hp,hq,h⟩
    refine ⟨p.coeff,q.coeff,fun x => ?_⟩
    rw [h,eval_eq_sum_range' (Nat.lt_succ_of_le hp),eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
    rfl
  · rintro ⟨c,d,h⟩
    obtain ⟨p,hp,he⟩ := represent m c
    obtain ⟨q,hq,hf⟩ := represent m d
    exact ⟨p,q,hp,hq,fun x => by rw [h,he,hf]⟩

-- Express a violation by a nonzero value, and use excess multiplicity
-- (the last derivative index) instead of positive weights.
def violation (m : ℕ) (I : Set ℝ) : Prop :=
  ∃ f : ℝ → ℝ, basisSpace m f ∧ (∃ x, f x ≠ 0) ∧
    ∃ (s : Finset ℝ) (k : ℝ → ℕ), (∀ t ∈ s, t ∈ I) ∧
      (∀ t ∈ s, ∀ j ≤ k t, iteratedDeriv j f t = 0) ∧
      2*m+2 ≤ ∑ t ∈ s, (k t+1)

theorem zeros (m : ℕ) (I : Set ℝ) : zeroBound m I ↔ ¬violation m I := by
  constructor
  · rintro h ⟨f,hf,⟨x,hx⟩,s,k,hi,hv,hn⟩
    have b := h f ((basis m f).mpr hf) (fun e => hx (congrFun e x)) s
      (fun t => k t + 1) hi (fun _ _ => Nat.succ_pos _)
      (fun t ht j hj => hv t ht j (Nat.le_of_lt_succ hj))
    exact (Nat.not_succ_le_self _) (hn.trans b)
  · intro h f hf hn s w hi hp hv
    by_contra! gt
    apply h
    have ex : ∃ x, f x ≠ 0 := by
      by_contra! e
      exact hn (funext e)
    refine ⟨f,(basis m f).mp hf,ex,s,fun t => w t - 1,hi,?_,?_⟩
    · intro t ht j hj
      exact hv t ht j (by dsimp at hj; have := hp t ht; omega)
    · have e : (∑ t ∈ s, (w t - 1 + 1)) = ∑ t ∈ s, w t :=
        Finset.sum_congr rfl (fun t ht => Nat.sub_add_cancel (hp t ht))
      rw [e]
      exact gt
end PublishedCMP
