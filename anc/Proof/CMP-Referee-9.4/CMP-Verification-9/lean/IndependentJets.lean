import PhasePolynomial
open Complex Polynomial CMP6.Fourier
open scoped ComplexInnerProductSpace
noncomputable section
namespace CMP7
set_option maxHeartbeats 1150000
variable {a b : ℕ}

def pack (c : Fin a → ℂ) : ℂ[X] := ∑ i, C (c i)*pol i
theorem pack_eval (c : Fin a → ℂ) (t : ℝ) :
    (pack c).eval (t:ℂ) = ∑ i, c i*P i t := by
  simp only [pack,eval_finset_sum,eval_mul,eval_C,eval_pol]

theorem pack_zero (c : Fin a → ℂ) (hc : pack c=0) (j : Fin a) : c j=0 := by
  have he : (∑ i, c i • leg i)=0 := by
    apply ContinuousMap.ext; intro t
    have hh := pack_eval c t
    rw [hc,eval_zero] at hh
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    exact hh.symm
  have h := congrArg (fun g => ⟪unitP j,lift2 g⟫) he
  dsimp only at h
  rw [map_sum,map_zero,inner_sum,inner_zero_right] at h
  let s (i : Fin a) := c i/sc i
  have key (i : Fin a) : lift2 (c i • leg i) = s i • unitP i := by
    rw [map_smul,unitP,smul_smul,show s i*sc i=c i from div_mul_cancel₀ _
      (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')]
  simp_rw [key,inner_smul_right,orthonormal_iff_ite.mp unit_orth] at h
  have hz : s j=0 := by simpa [Fin.val_inj] using h
  exact (div_eq_zero_iff.mp hz).resolve_right
    (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')

def family (a b : ℕ) (u : ℝ) : Fin a ⊕ Fin b → Space :=
  Sum.elim (fun i => lift2 (leg i))
    (fun i => lift2 (cut (shift (-u) (P i)) (shift_cont (contP i) _)))
theorem family_span (a b : ℕ) (u : ℝ) :
    Submodule.span ℂ (Set.range (family a b u)) = sectionSpace a b u := by
  rw [sectionSpace,←Submodule.span_union]
  congr 1
  ext v
  constructor
  · rintro ⟨i|i,rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨i,rfl⟩
  rintro (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact ⟨Sum.inl i,rfl⟩
  · exact ⟨Sum.inr i,rfl⟩

def Pev (p : ℂ[X]) (t : ℝ) := p.eval (t:ℂ)
theorem pc (p : ℂ[X]) : Continuous (Pev p) :=
  continuous_iff_continuousAt.mpr fun x => (p.hasDerivAt (x:ℂ)).comp_ofReal.continuousAt

theorem family_indep (a b : ℕ) {u : ℝ} (hu : u ≠ 0) :
    LinearIndependent ℂ (family a b u) := by
  rw [Fintype.linearIndependent_iff]
  intro d hd
  let c (i : Fin a) := d (.inl i)
  let r (i : Fin b) := d (.inr i)
  let f := fun t => Pev (pack c) t + shift (-u) (Pev (pack r)) t
  have hf : Continuous f := (pc _).add (shift_cont (pc _) _)
  have hv : cut f hf = (∑ i, c i • leg i) +
      ∑ j, r j • cut (shift (-u) (P j)) (shift_cont (contP j) _) := by
    apply ContinuousMap.ext
    intro t
    simp only [ContinuousMap.add_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    change (pack c).eval (t:ℂ)+kernel (-u) t*(pack r).eval (t:ℂ)=
      (∑ i, c i * P i t) + ∑ j, r j * (kernel (-u) t * P j t)
    rw [pack_eval,pack_eval,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have he : lift2 (cut f hf)=0 := by
    rw [hv,map_add,map_sum,map_sum]
    simp_rw [map_smul]
    rw [Fintype.sum_sum_type] at hd
    exact hd
  obtain ⟨hL,hR⟩ := separate (neg_ne_zero.mpr hu) (pack c) (pack r)
    (fun _ ht => cont_zero hf he _ (Set.Ioo_subset_Icc_self ht))
  rintro (i|j)
  · exact pack_zero c hL i
  exact pack_zero r hR j
end CMP7
