import IndependentJets
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open Complex CMP6 CMP6.Fourier
open scoped ComplexInnerProductSpace
noncomputable section
namespace CMP7
set_option maxHeartbeats 1200000

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
def gram (f : ι → Space) (g : κ → Space) (σ : ι ≃ κ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ⟪g (σ i),f j⟫

theorem gram_nonzero (f : ι → Space) (g : κ → Space) (σ : ι ≃ κ)
    (hi : LinearIndependent ℂ f)
    (hp : Submodule.span ℂ (Set.range f) ⊓ (Submodule.span ℂ (Set.range g))ᗮ = ⊥) :
    (gram f g σ).det ≠ 0 := by
  rw [←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_injective_iff_isUnit]
  intro c d hcd
  have hz : (gram f g σ).mulVec (c-d)=0 := by rw [Matrix.mulVec_sub,hcd,sub_self]
  let v := ∑ j, (c-d) j • f j
  have ho (i : κ) : ⟪g i,v⟫=0 := by
    obtain ⟨k,rfl⟩ := σ.surjective i
    have h := congrFun hz k
    simp only [Matrix.mulVec,dotProduct,gram,Matrix.of_apply,Pi.zero_apply] at h
    unfold v
    simp_rw [inner_sum,inner_smul_right,mul_comm ((c-d) _)]
    exact h
  have hs : v ∈ Submodule.span ℂ (Set.range f) ⊓ (Submodule.span ℂ (Set.range g))ᗮ := by
    refine ⟨(Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c-d,rfl⟩,?_⟩
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    obtain ⟨r,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
    simp [sum_inner,inner_smul_left,ho]
  rw [hp] at hs
  exact sub_eq_zero.mp (funext ((Fintype.linearIndependent_iff.mp hi) (c-d) hs))

theorem even_det (a b : ℕ) {u : ℝ} (hu : 0 < u) :
    (gram (family a b u) (family a b u) (Equiv.refl _)).det ≠ 0 := by
  apply gram_nonzero _ _ _ (family_indep _ _ hu.ne')
  exact (Submodule.orthogonal_disjoint _).eq_bot

def rowOrder (a b : ℕ) : Fin a ⊕ Fin (b+1) ≃ Fin (a+1) ⊕ Fin b :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin];omega)

def mixed (a b : ℕ) (u : ℝ) :=
  gram (family a (b+1) u) (family (a+1) b u) (rowOrder a b)

variable {a b m : ℕ} {u : ℝ}
theorem mixed_of_tail (hu : 0 < u) (hp : TailPositive a b u) : (mixed a b u).det ≠ 0 := by
  apply gram_nonzero _ _ _ (family_indep _ _ hu.ne')
  rw [family_span,family_span]
  exact sections_of_tail hp hu.ne'

-- An unconditional determinant theorem in the analytic range.
theorem mixed_det (hm : 161 ≤ m ∨ b=1) (hb : 1 ≤ b) (hs : a+b=m) (hab : b ≤ a)
    (hu : 0 < u) (hl : u ≤ xi m) : (mixed a b u).det ≠ 0 :=
  mixed_of_tail hu (fun A hc f hn hf => mixed_power hm hb hs hab hu hl A hc f hn hf)

-- Isolate the exact finite obligation. A single test point per split suffices.
def SmallOrders := ∀ a b : ℕ, 2 ≤ b → b ≤ a → a+b ≤ 160 →
  ∃ x : ℝ, xi (a+b) ≤ x ∧ TailPositive a b x

theorem all_mixed_of_small (small : SmallOrders) (hb : 1 ≤ b) (hab : b ≤ a)
    (hu : 0 < u) (hl : u ≤ xi (a+b)) : (mixed a b u).det ≠ 0 := by
  by_cases h : 161 ≤ a+b ∨ b=1
  · exact mixed_det h hb rfl hab hu hl
  obtain ⟨x,hx,ht⟩ := small a b (by omega) hab (by omega)
  apply mixed_of_tail hu
  intro A hc f hn hf
  exact A.transfer hc hu (hl.trans hx) _ ⟨b,rfl⟩ f (ht A hc f hn hf)
end CMP7
