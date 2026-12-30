import Concrete
open Finset Audit
open scoped RealInnerProductSpace
noncomputable section
namespace CMP6
set_option maxHeartbeats 1200000
variable {a b p : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {I : Type} {N : Nodes b p} {x : ℝ}

def mix (c : Fin (p+1) → Fin b → ℝ) (r : Fin (p+1) → ℝ) (k : Fin b) :=
  ∑ i, c i k*r i
theorem mix_eval (c : Fin (p+1) → Fin b → ℝ) (r : Fin (p+1) → ℝ) (z : ℝ) :
    Jacobi.eval (mix c r) z = ∑ i, Jacobi.eval (c i) z*r i := by
  unfold Jacobi.eval mix
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

def lift (A : Jacobi a H) (U : H →ₗ[ℝ] H) (c : Fin (p+1) → Fin b → ℝ) :
    (Fin (p+1) → ℝ) →ₗ[ℝ] H where
  toFun r := A.combo U (mix c r)
  map_add' r v := by
    simp only [Jacobi.combo,mix,Pi.add_apply,mul_add,sum_add_distrib,add_smul]
  map_smul' d r := by
    have hm (k : Fin b) : mix c (d • r) k = d * mix c r k := by
      simp only [mix,Pi.smul_apply,smul_eq_mul,mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    change A.combo U (mix c (d • r))=d • A.combo U (mix c r)
    simp only [Jacobi.combo,hm,mul_smul,Finset.smul_sum]

variable [CompleteSpace H]
-- All operator, inverse-power span, positive-complement, and signed
-- representation hypotheses of Audit.assembled are discharged here.
theorem compression (Z : Layout N a x I) (A : Jacobi a H) (hc : IsCompactOperator A.J)
    (f : H) (hf : f ≠ 0)
    (tail : ∀ j < b, ⟪(A.L x^j) (A.e 0),f⟫=0) :
    0 < ⟪(A.L x ^ (2*b+1)) f,f⟫ := by
  have h := A.invertible hc x Z.regular
  let U := (LinearEquiv.ofBijective (A.L x) h).symm.toLinearMap
  have hu (v : H) : A.L x (U v) = v := (LinearEquiv.ofBijective (A.L x) h).apply_symm_apply v
  have hb := N.big
  choose c he using (fun i : Fin (p+1) => Poly.coefficients (by omega : 0 < b) (Poly.column N i))
  refine Audit.assembled N (A.L x) U (Z.project A) (lift A U c) (A.symmetric x)
    hu h.1 (Z.positive_rest A hc) (A.e 0) f hf tail
    (fun r => ⟨mix c r,rfl⟩) Z.point Z.μ Z.support Z.nonnegative (Z.summable A hc U hu)
    Z.forward Z.nonneg Z.bound Z.splitMass Z.unit Z.positive Z.negW Z.low ?_
  intro r
  apply Z.signed_blocks A hc U hu (mix c r) r
  intro y
  rw [mix_eval]
  exact sum_congr rfl (fun i _ => by rw [he])

open Fourier
-- No Hilbert space, Jacobi matrix or eigenbasis is part of the input.
-- A nonzero, square summable tail of real phase coefficients cannot
-- yield a vanishing Legendre pairing after b and b+1 multiplications.
theorem exclude (Z : Layout N a x I) {y : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (R : ℂ →ₗ[ℝ] ℝ) {q : ℝ → ℂ} (hq : Continuous q)
    (h0 : ∀ i ≤ a+b, moment i q = 0)
    (hs : Summable (fun i => entry R q (a+i)^2))
    (hn : ∃ i, entry R q (a+i) ≠ 0) :
    ¬HasSum (paired R (run y q b) (run y q (b+1))) 0 := by
  intro hbad
  let K := ↥(lp (fun _ : ℕ => ℝ) 2)
  let e : HilbertBasis ℕ ℝ K := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ K)
  obtain ⟨A,_,hc⟩ := construct e a
  let f : K := A.e.repr.symm ⟨fun i => entry R q (a+i),by
    apply memℓp_gen
    simpa [Real.norm_eq_abs] using hs⟩
  have hf (i : ℕ) : ⟪A.e i,f⟫=entry R q (a+i) := by
    rw [←A.e.repr_apply_apply]
    unfold f
    rw [LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨i,hi⟩ := hn
  have he : f ≠ 0 := fun h => hi (by rw [←hf,h,inner_zero_right])
  have hp := compression Z A hc f he (annihilates R A hq x b h0 f hf)
  have hl := A.transfer hc hy hyx _ (show Odd (2*b+1) from ⟨b,rfl⟩) f hp
  exact hl.ne' (null_power R A hq y b h0 f hf hbad)
end CMP6
