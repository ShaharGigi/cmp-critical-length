import Critical
import Flip
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Filter Topology Set Finset Real
noncomputable section
namespace Next75

-- The ODE determinant touches zero at L. Simplicity forces a negative value
-- arbitrarily close on the right. No global monotonicity is assumed.
theorem negative_split (f : ℝ → ℝ) (L w d dd p q : ℝ)
    (hw : L < w) (left : ∀ x, x < L → 0 ≤ f x)
    (he : f L = 0) (hd : HasDerivAt f d L)
    (hj : f L*dd - d^2 = p*q) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ x, L < x ∧ x < w ∧ f x < 0 := by
  by_contra! h
  have hmin : IsLocalMin f L := by
    filter_upwards [gt_mem_nhds hw] with x hx
    change f L ≤ f x
    rw [he]
    rcases lt_trichotomy x L with h'|h'|h'
    · exact left x h'
    · subst x; exact he.ge
    · exact h x h' hx
  exact simple_root _ _ _ _ _ hj he hp hq (hmin.hasDerivAt_eq_zero hd)

-- Every sign-corrected cofactor across the split has the same negative limit
-- after division by positive factors. A single finite grid suffices.
theorem cluster_eventual {n : ℕ}
    (G : ℕ → Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hG : ∀ᶠ k in atTop, 0 < (G k).det)
    (b : Fin (n+1) → Bool) (u v : Fin (n+1)) (hu : b u ≠ b v)
    (J : ℝ) (neg : J < 0)
    (scale : Fin (n+1) → Fin (n+1) → ℕ → ℝ)
    (hs : ∀ i j, b i ≠ b j → ∀ᶠ k in atTop, 0 < scale i j k)
    (lim : ∀ i j, b i ≠ b j → Tendsto (fun k =>
      ((G k).submatrix j.succAbove i.succAbove).det / scale i j k) atTop (𝓝 J)) :
    ∀ᶠ k in atTop, energy (G k) alt <
      energy (G k) (fun i => if b i then -alt i else alt i) := by
  have h : ∀ᶠ k in atTop, ∀ i j, b i ≠ b j →
      ((G k).submatrix j.succAbove i.succAbove).det < 0 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : b i ≠ b j
    · filter_upwards [(lim i j h).eventually (gt_mem_nhds neg),hs i j h] with k hk hv
      intro _
      have ht := (div_lt_iff₀ hv).mp hk
      simpa using ht
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hG,h] with k hg hf
  exact flip_block (G k) hg b u v hu hf

-- Analytic envelope used to certify the fixed defect.  Clamp the maximum
-- of c exp(-2dc) to the given bandwidth box at u.
theorem tangent (c d u : ℝ) (hu : 0 < u)
    (clamp : (c-u)*(1-2*d*u) ≤ 0) :
    c * exp (-2*d*c) ≤ u * exp (-2*d*u) := by
  have h : c ≤ u*exp ((-2*d*u)-(-2*d*c)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hu.le)
    nlinarith
  rw [exp_sub,←mul_div_assoc] at h
  exact (le_div_iff₀ (exp_pos _)).mp h

theorem certificate_sum {I : Type} [Fintype I]
    (T N L p target : ℝ) (hn : 0 < N) (hp : 0 < p)
    (A B : I → ℝ)
    (trunc : L^2*N-T ≤ (∑ i, A i)/p)
    (bins : ∀ i, A i ≤ N*B i)
    (last : ∑ i, B i < p*(L^2-target)) :
    target*N < T := by
  have h := sum_le_sum (s:=univ) (fun i _ => bins i)
  rw [←Finset.mul_sum] at h
  have hu := h.trans_lt (mul_lt_mul_of_pos_left last hn)
  have hv := (le_div_iff₀ hp).mp trunc
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith

-- Locations of C_m and U_m agree as soon as the forward implication and the
-- two-cluster obstruction hold. This endpoint conclusion does not use CMP.
theorem exact_cutoff (contract altmax : ℝ → Prop) (L : ℝ)
    (lower : ∀ c, 0 < c → 2*c ≤ L → contract c)
    (transfer : ∀ c, 0 < c → contract c → altmax c)
    (upper : ∀ c, 0 < c → L < 2*c → ¬altmax c) (c : ℝ) (hc : 0 < c) :
    (contract c ↔ c ≤ L/2) ∧ (altmax c ↔ c ≤ L/2) := by
  have h : altmax c → c ≤ L/2 := fun a => by
    by_contra! ht
    exact upper c hc (by linarith) a
  have k : c ≤ L/2 → contract c := fun u => lower c hc (by linarith)
  exact ⟨⟨h ∘ transfer c hc,k⟩,⟨h,transfer c hc ∘ k⟩⟩
end Next75
