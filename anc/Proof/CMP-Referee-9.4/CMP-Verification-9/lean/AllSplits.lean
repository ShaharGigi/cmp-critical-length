import WaveSpace
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

variable {m n r s : ℕ} {y : ℝ}

-- This is local in m. The large-order theorem has no finite hypotheses.
def Admissible (m : ℕ) := ∀ a b : ℕ, a+b=m → 2 ≤ b → b ≤ a →
    ∃ x, xi m ≤ x ∧ TailPositive a b x
theorem auto_range (m : ℕ) (h : m ≤ 3 ∨ 161 ≤ m) : Admissible m := by
  intro a b he hb ha
  have hm : 161 ≤ m := by omega
  exact ⟨xi m,le_rfl,fun A hc f hn hf =>
    mixed_power (.inl hm) (by omega) he ha (first m).1.1 le_rfl A hc f hn hf⟩

theorem admissible (H : SmallOrders) (m : ℕ) : Admissible m := by
  by_cases h : 161 ≤ m
  · exact auto_range m (.inr h)
  intro a b he hb ha
  subst m;exact H a b hb ha (by omega)

theorem odd_cut (H : Admissible m) (hy : 0<y) (hl : y < xi m) {a b : ℕ}
    (hs : a+b=m) (hle : b ≤ a) : Free (m+1) (2*a+1) (2*b+1) y := by
  by_cases hb : b=0
  · subst b
    simp only [add_zero] at hs
    subst a
    simpa using pure_free hy (before m hy hl).ne'
  by_cases h1 : b=1
  · exact mixed_free (.inr h1) (by omega) hs hle hy hl.le
  obtain ⟨x,hx,ht⟩ := H a b hs (by omega) hle
  have hp : TailPositive a b y := fun A hc f hn hf =>
    A.transfer hc hy (hl.le.trans hx) _ ⟨b,rfl⟩ f (ht A hc f hn hf)
  have h := hermite_of_test hy (gram_test (rowOrder a b) (mixed_of_tail hy hp))
  convert h using 1 <;> omega

theorem reverse_cut (h : Free n r s y) : Free n s r y := by
  intro p q hp hq hb
  let g := fun t => wave p q (t+y)
  have hm : Member n (fun t => g (-t)) := member_flip (member_shift ⟨p,q,hp,hq,rfl⟩ y)
  obtain ⟨P,Q,hP,hQ,hf⟩ := hm
  have hv : both r s y (wave P Q) := by
    rw [hf]
    constructor
    · intro i hi
      rw [iteratedDeriv_comp_neg]
      unfold g
      rw [iteratedDeriv_comp_add_const]
      simp [hb.2 i hi]
    intro i hi
    rw [iteratedDeriv_comp_neg]
    unfold g
    rw [iteratedDeriv_comp_add_const]
    simp [hb.1 i hi]
  obtain ⟨rfl,rfl⟩ := h _ _ hP hQ hv
  rw [zero_wave] at hf
  apply wave_unique
  funext t
  have he := congrFun hf (y-t)
  change 0=wave p q (-(y-t)+y) at he
  rw [show -(y-t)+y=t by ring] at he
  exact he.symm

theorem half_cut (H : Admissible m) (hy : 0<y) (hl : y < xi m)
    (he : r+s=2*(m+1)) (hs : s ≤ r) : Free (m+1) r s y := by
  by_cases h : s%2=0
  · have h' := even_free (r/2) (s/2) hy
    convert h' using 1 <;> omega
  have h' := odd_cut H hy hl (a:=r/2) (b:=s/2) (by omega) (by omega)
  convert h' using 1 <;> omega

theorem all_cuts (H : Admissible m) (hy : 0<y) (hl : y < xi m) (he : r+s=2*(m+1)) :
    Free (m+1) r s y := by
  rcases le_total s r with h|h
  · exact half_cut H hy hl he h
  exact reverse_cut (half_cut H hy hl (by omega) h)
end CMP8
