import MixedEndpoint
open Complex CMP6 CMP6.Fourier
open scoped ComplexConjugate ComplexInnerProductSpace
noncomputable section
namespace CMP7
set_option maxHeartbeats 950000
variable {a b m : ℕ} {u : ℝ} {w : ℝ → ℂ}

def globalImages : Submodule ℂ Space where
  carrier := {v | ∃ q : ℝ → ℂ, ∃ hc : Continuous q, lift2 (cut q hc)=v}
  zero_mem' := by
    refine ⟨0,continuous_const,?_⟩
    exact map_zero lift2
  add_mem' := by
    rintro _ _ ⟨q,hq,rfl⟩ ⟨r,hr,rfl⟩
    refine ⟨fun t => q t+r t,hq.add hr,?_⟩
    exact map_add lift2 (cut q hq) (cut r hr)
  smul_mem' := by
    rintro c _ ⟨q,hq,rfl⟩
    refine ⟨fun t => c • q t,continuous_const.smul hq,?_⟩
    exact map_smul lift2 c (cut q hq)

theorem represented (a b : ℕ) (u : ℝ) : sectionSpace a b u ≤ globalImages := by
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i,rfl⟩
    exact ⟨P i,contP i,rfl⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨shift (-u) (P i),shift_cont (contP i) _,rfl⟩

theorem jets_iff (hw : Continuous w) :
    lift2 (cut w hw) ∈ (sectionSpace a b u)ᗮ ↔ Jet a w ∧ Jet b (shift u w) := by
  refine ⟨fun h => ?_,fun h => section_orth hw h.1 h.2⟩
  rw [Submodule.mem_orthogonal] at h
  constructor
  · intro i hi
    rw [←ip_leg hw]
    apply h
    unfold sectionSpace
    apply SetLike.le_def.mp le_sup_left
    exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  intro i hi
  have hm : lift2 (cut (shift (-u) (P i)) (shift_cont (contP i) _)) ∈ sectionSpace a b u := by
    unfold sectionSpace
    apply SetLike.le_def.mp le_sup_right
    exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  have hv := h _ hm
  rw [ip] at hv
  have he (t : ℝ) : w t*conj (shift (-u) (P i) t)=P i t*shift u w t := by
    simp only [shift,kernel,map_mul,realP,←Complex.exp_conj,ofReal_neg,conj_I,
      conj_ofReal,map_neg,neg_mul,mul_neg,neg_neg]
    ring
  simp_rw [he] at hv
  exact hv

theorem sections_of_tail (hp : TailPositive a b u) (hu : u ≠ 0) :
    sectionSpace a (b+1) u ⊓ (sectionSpace (a+1) b u)ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  obtain ⟨q,hq,rfl⟩ := represented _ _ _ hv.1
  change lift2 (cut q hq)=0
  by_contra hn
  obtain ⟨hL,hR⟩ := (jets_iff hq).mp hv.2
  obtain ⟨h1,h2,h3⟩ := endpoint_of_tail hp hu hq (section_nontrivial hq hn) hL hR
  have ht := section_orth (advance_cont hq u) h1 h2
  have hz := (Submodule.mem_orthogonal _ _).mp ht _ hv.1
  have he := inner_conj_symm (𝕜:=ℂ) (lift2 (cut (advance u q) (advance_cont hq u))) (lift2 (cut q hq))
  rw [hz,map_zero,ip] at he
  rw [←he] at h3
  exact (lt_irrefl 0) h3

-- At any positive length through the first pure zero, a right-section
-- linear combination orthogonal to every left section is zero in L².
theorem mixed_sections (hm : 161 ≤ m ∨ b=1) (hb : 1 ≤ b) (hs : a+b=m) (hab : b ≤ a)
    (hu : 0 < u) (hl : u ≤ xi m) :
    sectionSpace a (b+1) u ⊓ (sectionSpace (a+1) b u)ᗮ = ⊥ :=
  sections_of_tail (fun A hc f hn hf => mixed_power hm hb hs hab hu hl A hc f hn hf) hu.ne'
end CMP7
