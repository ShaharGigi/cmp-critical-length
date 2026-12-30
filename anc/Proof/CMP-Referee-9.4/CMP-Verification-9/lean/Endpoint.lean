import Jets
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
namespace CMP6.Fourier
open Complex Finset
set_option maxHeartbeats 750000
variable {a b p : ℕ} {x y : ℝ} {q : ℝ → ℂ}

def quadrature (q r : ℝ → ℂ) (i : ℕ) :=
  (2*(i:ℝ)+1)*(moment i q*conj (moment i r)).re

theorem split_phase (q r : ℝ → ℂ) (i : ℕ) :
    quadrature q r i=paired reCLM.toLinearMap q r i+paired imCLM.toLinearMap q r i := by
  have hu : phase i q * conj (phase i r)=moment i q * conj (moment i r) := by
    rw [phase,phase,map_mul,map_pow,mul_mul_mul_comm,←mul_pow,conj_I,mul_neg,I_mul_I,
      neg_neg,one_pow,one_mul]
  rw [quadrature,←hu]
  unfold paired val
  simp only [ContinuousLinearMap.coe_coe,reCLM_apply,imCLM_apply,mul_re,conj_re,conj_im]
  ring

theorem paired_nn (R : ℂ →ₗ[ℝ] ℝ) (q : ℝ → ℂ) (i : ℕ) : 0 ≤ paired R q q i := by
  rw [paired,mul_assoc,←sq]; positivity

theorem part_energy (G : Geometry a b p x) (hy : 0 < y) (hyx : y ≤ x)
    (R : ℂ →ₗ[ℝ] ℝ) (hq : Continuous q) (h0 : ∀ i ≤ a+b, moment i q=0)
    (hs : Summable (paired R q q)) :
    ∃ E : ℝ, HasSum (paired R (run y q b) (run y q (b+1))) E ∧ 0 ≤ E ∧
      (E=0 → ∀ i, paired R q q i=0) := by
  let K := ↥(lp (fun _ : ℕ => ℝ) 2)
  let e : HilbertBasis ℕ ℝ K := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ K)
  obtain ⟨A,_,hc⟩ := construct e a
  have he (i : ℕ) : entry R q (a+i)^2=paired R q q (i+(a+1)) := by
    rw [entry,mul_pow,ws,paired,show i+(a+1)=a+i+1 by omega,D]
    push_cast;ring
  have hm : Summable (fun i => entry R q (a+i)^2) :=
    ((summable_nat_add_iff (a+1)).mpr hs).congr (fun i => (he i).symm)
  let f : K := A.e.repr.symm ⟨fun i => entry R q (a+i),by
    apply memℓp_gen
    simpa [Real.norm_eq_abs] using hm⟩
  have hf (i : ℕ) : ⟪A.e i,f⟫=entry R q (a+i) := by
    rw [←A.e.repr_apply_apply]
    unfold f
    rw [LinearIsometryEquiv.apply_symm_apply]
  have pos (hne : f ≠ 0) : 0 < ⟪(A.L y ^ (2*b+1)) f,f⟫ := by
    have hp := compression G.layout A hc f hne (annihilates R A hq x b h0 f hf)
    exact A.transfer hc hy hyx _ (show Odd (2*b+1) from ⟨b,rfl⟩) f hp
  let z := paired R (run y q b) (run y q (b+1))
  refine ⟨⟪(A.L y ^ (2*b+1)) f,f⟫,?_,?_,?_⟩
  · have hz : ∑ i ∈ range (a+1), z i = 0 := by
      apply sum_eq_zero
      intro i hi
      have hi' := mem_range.mp hi
      simp [z,paired,val,phase,vanishes hq y (a+b) h0 b i (by omega)]
    have hp := A.e.hasSum_inner_mul_inner ((A.L y ^ b) f) ((A.L y ^ (b+1)) f)
    change HasSum z _
    rw [←hasSum_nat_add_iff' (a+1),hz,sub_zero,show 2*b+1=(b+1)+b by omega,pow_add,
      Module.End.mul_apply,SplitTest.move_pow _ (A.symmetric y)]
    refine hp.congr_fun (fun i => ?_)
    rw [real_inner_comm (A.e i),coordinates R A hq y b h0 f hf b (by omega),
        coordinates R A hq y b h0 f hf (b+1) (by omega)]
    unfold z paired entry
    rw [show i+(a+1)=a+i+1 by omega,mul_mul_mul_comm,←sq,ws,D]
    push_cast;ring
  · by_cases h : f=0
    · simp [h]
    exact (pos h).le
  intro h i
  have hf0 : f=0 := by by_contra hh;exact (pos hh).ne' h
  by_cases hl : i ≤ a
  · simp [paired,val,phase,h0 i (by omega)]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : a+1 ≤ i)
  rw [hj,add_comm,←he,←hf,hf0,inner_zero_right]
  norm_num

-- Two scalar Parseval inputs. No Hermitian-symmetry hypothesis on q.
theorem jet_exclusion (G : Geometry a b p x) (hy : 0 < y) (hyx : y ≤ x)
    (hq : Continuous q) (hj : ∀ i ≤ a+b, iteratedDeriv i (transform q) 0=0)
    {E : ℝ} (he : 0 < E) (hs : HasSum (quadrature q q) E) :
    ¬HasSum (quadrature (run y q b) (run y q (b+1))) 0 := by
  intro hz
  have h0 := jet_moments hq _ hj
  have hR := Summable.of_nonneg_of_le (paired_nn reCLM.toLinearMap q)
    (fun i => by rw [split_phase]; exact le_add_of_nonneg_right (paired_nn _ _ _)) hs.summable
  have hI := Summable.of_nonneg_of_le (paired_nn imCLM.toLinearMap q)
    (fun i => by rw [split_phase]; exact le_add_of_nonneg_left (paired_nn _ _ _)) hs.summable
  obtain ⟨r,hr,r0,hr'⟩ := part_energy G hy hyx _ hq h0 hR
  obtain ⟨i,hi,i0,hi'⟩ := part_energy G hy hyx _ hq h0 hI
  have ht : r+i=0 := (hr.add hi).unique (hz.congr_fun fun j => (split_phase _ _ j).symm)
  have hq0 : quadrature q q=0 := by
    funext j
    rw [split_phase,hr' (by linarith),hi' (by linarith),zero_add]
    rfl
  rw [hq0] at hs
  exact he.ne (hasSum_zero.unique hs)
end CMP6.Fourier
