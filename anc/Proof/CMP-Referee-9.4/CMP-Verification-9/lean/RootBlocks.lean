import RootOrder
open CMP6 Audit Real
noncomputable section
namespace CMP7
set_option maxHeartbeats 900000

def posRoot (n i : ℕ) : Roots n := ⟨root n i,(root_pos n i).ne',root_zero n i⟩

def signed (n : ℕ) : (ℕ ⊕ ℕ) ≃ Roots n := by
  refine Equiv.ofBijective (Sum.elim (posRoot n) (fun i => reflect (posRoot n i))) ⟨?_,?_⟩
  · rintro (i|i) (j|j) he
    · have h : root n i=root n j := congrArg Subtype.val he
      rw [(root_mono n).injective h]
    · have h : root n i= -root n j := congrArg Subtype.val he
      linarith [root_pos n i,root_pos n j]
    · have h : -root n i=root n j := congrArg Subtype.val he
      linarith [root_pos n i,root_pos n j]
    · have h : -root n i= -root n j := congrArg Subtype.val he
      rw [(root_mono n).injective (neg_injective h)]
  · intro z
    rcases lt_or_gt_of_ne z.property.1 with hz|hz
    · obtain ⟨i,hi⟩ := covers n _ (neg_pos.mpr hz) (reflect z).property.2
      refine ⟨Sum.inr i,Subtype.ext ?_⟩
      change -root n i=(z:ℝ)
      rw [hi,neg_neg]
    obtain ⟨i,hi⟩ := covers n z hz z.property.2
    exact ⟨Sum.inl i,Subtype.ext hi⟩

def splitN (k : ℕ) : Fin k ⊕ ℕ ≃ ℕ := by
  refine Equiv.ofBijective (Sum.elim Fin.val (fun i => k+i)) ⟨?_,?_⟩
  · rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (Fin.ext he)
    · change i.val=k+j at he;omega
    · change k+i=j.val at he;omega
    · exact congrArg Sum.inr (Nat.add_left_cancel he)
  intro i
  by_cases hi : i<k
  · exact ⟨Sum.inl ⟨i,hi⟩,rfl⟩
  exact ⟨Sum.inr (i-k),Nat.add_sub_of_le (by omega)⟩

def putFront (k : ℕ) : Fin k ⊕ (ℕ ⊕ ℕ) ≃ (ℕ ⊕ ℕ) :=
  (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr (splitN k) (Equiv.refl ℕ))

def blocks (a b p : ℕ) :
    (Fin (p+1) ⊕ (Fin (l b) ⊕ (ℕ ⊕ ℕ))) ≃ Roots a :=
  ((Equiv.sumCongr (Equiv.refl _) (putFront (l b))).trans (putFront (p+1))).trans (signed a)

theorem between_roots (a : ℕ) (x : ℝ) (hlt : xi a < x) (hr : Regular a x) :
    ∃ p, root a p < x ∧ x < root a (p+1) := by
  have he := above a x
  have hs := Nat.find_spec he
  cases h : Nat.find he with
  | zero => rw [h] at hs;exact False.elim ((not_le.mpr hlt) hs.le)
  | succ p =>
    rw [h] at hs
    have hl : root a p ≤ x := le_of_not_gt (Nat.find_min he (show p < Nat.find he by omega))
    exact ⟨p,lt_of_le_of_ne hl (hr (posRoot a p)),hs⟩

theorem regular_above (a : ℕ) {c t : ℝ} (hp : 0 < c) (hc : c < t) :
    ∃ x, c < x ∧ x < t ∧ Regular a x := by
  obtain ⟨r,hr⟩ := next_ex a c
  obtain ⟨x,hx,hu⟩ := exists_between (lt_min hc hr.1.1)
  refine ⟨x,hx,(lt_min_iff.mp hu).1,?_⟩
  intro z he
  have h := hr.2 (show (z:ℝ) ∈ {s | c < s ∧ 0 < s ∧ sph s a=0} from
    ⟨he.symm ▸ hx,by exact he.symm ▸ (by linarith : 0 < x),z.property.2⟩)
  rw [he] at h
  exact (not_le.mpr (lt_min_iff.mp hu).2) h
end CMP7
