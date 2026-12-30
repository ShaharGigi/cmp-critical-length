import CubicPower
import Growing
open CMP6 CMP6.Fourier Complex Finset
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
namespace CMP7
set_option maxHeartbeats 1200000
variable {a b m : ℕ} {u : ℝ} {q : ℝ → ℂ}

theorem mixed_power {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hm : 161 ≤ m ∨ b=1) (hb : 1 ≤ b) (hs : a+b=m) (hab : b ≤ a)
    (hu : 0 < u) (hl : u ≤ xi m) (A : Jacobi a H) (hc : IsCompactOperator A.J)
    (f : H) (hne : f ≠ 0) (hf : ∀ i < b, ⟪A.e i,f⟫=0) :
    0 < ⟪(A.L u ^ (2*b+1)) f,f⟫ := by
  by_cases he : b=1
  · subst b
    subst m
    exact cubic_power A hc hab hu hl f hne (hf 0 (by omega))
  exact growing_power (hm.resolve_right he) (by omega) hs hab hu hl A hc f hne hf

-- This interface also allows a later application of a small-order certificate.
abbrev SeqSpace := ↥(lp (fun _ : ℕ => ℝ) 2)
def TailPositive (a b : ℕ) (u : ℝ) := ∀ A : Jacobi a SeqSpace, IsCompactOperator A.J →
  ∀ f : SeqSpace, f ≠ 0 → (∀ i < b, ⟪A.e i,f⟫=0) → 0 < ⟪(A.L u ^ (2*b+1)) f,f⟫

theorem component_energy (ht : TailPositive a b u)
    (R : ℂ →ₗ[ℝ] ℝ) (hq : Continuous q) (h0 : ∀ i ≤ a+b, moment i q=0)
    (hs : Summable (paired R q q)) :
    ∃ E : ℝ, HasSum (paired R (run u q b) (run u q (b+1))) E ∧ 0 ≤ E ∧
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
  have pos (hne : f ≠ 0) : 0 < ⟪(A.L u ^ (2*b+1)) f,f⟫ := by
    apply ht A hc f hne
    intro i hi
    rw [hf,entry,Fourier.val,phase,h0 _ (by omega),mul_zero,map_zero,mul_zero]
  let z := paired R (run u q b) (run u q (b+1))
  refine ⟨⟪(A.L u ^ (2*b+1)) f,f⟫,?_,?_,?_⟩
  · have hz : ∑ i ∈ range (a+1), z i = 0 := by
      apply sum_eq_zero
      intro i hi
      have hi' := mem_range.mp hi
      simp [z,paired,Fourier.val,phase,vanishes hq u (a+b) h0 b i (by omega)]
    have hp := A.e.hasSum_inner_mul_inner ((A.L u ^ b) f) ((A.L u ^ (b+1)) f)
    change HasSum z _
    rw [←hasSum_nat_add_iff' (a+1),hz,sub_zero,show 2*b+1=(b+1)+b by omega,pow_add,
      Module.End.mul_apply,SplitTest.move_pow _ (A.symmetric u)]
    refine hp.congr_fun (fun i => ?_)
    rw [real_inner_comm (A.e i),coordinates R A hq u b h0 f hf b (by omega),
        coordinates R A hq u b h0 f hf (b+1) (by omega)]
    unfold z paired entry
    rw [show i+(a+1)=a+i+1 by omega,mul_mul_mul_comm,←sq,ws,D]
    push_cast;ring
  · by_cases h : f=0
    · simp [h]
    exact (pos h).le
  intro h i
  have hf0 : f=0 := Classical.byContradiction (fun hh => (pos hh).ne' h)
  by_cases hl : i ≤ a
  · simp [paired,Fourier.val,phase,h0 i (by omega)]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : a+1 ≤ i)
  rw [hj,add_comm,←he,←hf,hf0,inner_zero_right]
  norm_num

theorem moment_tail (h : TailPositive a b u)
    (hq : Continuous q) (hn : ∃ w, transform q w ≠ 0)
    (h0 : ∀ i ≤ a+b, moment i q=0) :
    0 < (∫ t in (-1:ℝ)..1, run u q b t * conj (run u q (b+1) t)).re := by
  have hs := legendre_parseval hq hq
  have ht := legendre_parseval (run_cont hq u b) (run_cont hq u (b+1))
  have hR := Summable.of_nonneg_of_le (paired_nn reCLM.toLinearMap q)
    (fun i => by rw [split_phase]; exact le_add_of_nonneg_right (paired_nn _ _ _)) hs.summable
  have hI := Summable.of_nonneg_of_le (paired_nn imCLM.toLinearMap q)
    (fun i => by rw [split_phase]; exact le_add_of_nonneg_left (paired_nn _ _ _)) hs.summable
  obtain ⟨r,hr,r0,hr'⟩ := component_energy h _ hq h0 hR
  obtain ⟨i,hi,i0,hi'⟩ := component_energy h _ hq h0 hI
  have he := (hr.add hi).unique (ht.congr_fun fun j => (split_phase _ _ j).symm)
  have hu : 0 < r+i := by
    by_contra! hh
    have hq0 : quadrature q q=0 := by
      funext j
      rw [split_phase,hr' (by linarith),hi' (by linarith),zero_add]
      rfl
    rw [hq0] at hs
    exact (nonzero_energy hq hn).ne (hasSum_zero.unique hs)
  rw [he] at hu
  exact pos_of_mul_pos_right hu (by norm_num : (0:ℝ) ≤ 2)

-- The only case restriction left here is m ≤ 160 with b ≥ 2.
theorem mixed_fourier (hm : 161 ≤ m ∨ b=1) (hb : 1 ≤ b) (hb' : 2*b ≤ m)
    (hu : 0 < u) (hl : u ≤ xi m)
    (hq : Continuous q) (hn : ∃ w, transform q w ≠ 0)
    (hj : ∀ i ≤ m, iteratedDeriv i (transform q) 0=0) :
    (∀ n ≤ b+1, ∀ w : ℝ, (w:ℂ)^n*transform (run u q n) w =
      ((w:ℂ)-u)^n*transform q w) ∧
    0 < (∫ t in (-1:ℝ)..1, run u q b t * conj (run u q (b+1) t)).re := by
  have h : TailPositive (m-b) b u := fun A hc f hne hf =>
    mixed_power hm hb (by omega) (by omega) hu hl A hc f hne hf
  have h0 : ∀ i ≤ m-b+b, iteratedDeriv i (transform q) 0=0 :=
    fun i hi => hj i (by omega)
  exact ⟨fun n hn w => multiplied hq h0 u w n hn,moment_tail h hq hn (jet_moments hq _ h0)⟩
end CMP7
