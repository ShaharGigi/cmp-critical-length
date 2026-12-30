import LegBasis
open Complex MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace
noncomputable section
namespace CMP6.Fourier
set_option maxHeartbeats 1400000
attribute [local instance] Measure.Subtype.measureSpace
def spanP := Submodule.span ℂ (Set.range unitP)
def xp (n j : ℕ) : C(↥seg,ℂ) :=
  ⟨fun x => ((x:ℝ):ℂ)^n*P j x,((continuous_ofReal.comp continuous_subtype_val).pow _).mul
    ((contP _).comp continuous_subtype_val)⟩

theorem xp_mem (n j : ℕ) : lift2 (xp n j) ∈ spanP := by
  induction n generalizing j with
  | zero =>
    have hh : sc j ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 (by positivity)))
    have hv : unitP j ∈ spanP := Submodule.subset_span (Set.mem_range_self _)
    rw [show xp 0 j = leg j by ext x; simp [xp,leg,cut]]
    simpa [unitP,inv_smul_smul₀ hh] using spanP.smul_mem (sc j)⁻¹ hv
  | succ n ih =>
    cases j with
    | zero =>
      rw [show xp (n+1) 0 = xp n 1 by ext x; simp [xp,P,pow_succ]]
      exact ih _
    | succ j =>
      have hv : xp (n+1) (j+1) = (2*(j:ℂ)+3)⁻¹ •
          (((j:ℂ)+2) • xp n (j+2) + ((j:ℂ)+1) • xp n j) := by
        apply ContinuousMap.ext
        intro u
        simp only [xp,ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul]
        change ((u:ℝ):ℂ)^(n+1) * P (j+1) u = (2*(j:ℂ)+3)⁻¹ * (((j:ℂ)+2)*(((u:ℝ):ℂ)^n * P (j+2) u)+((j:ℂ)+1)*(((u:ℝ):ℂ)^n * P j u))
        rw [P.eq_3]
        have hn := nc j
        have hm : 2*(j:ℂ)+3 ≠ 0 := by exact_mod_cast (show 2*j+3 ≠ 0 by omega)
        rw [pow_succ];field_simp;ring
      rw [hv,map_smul,map_add,map_smul,map_smul]
      exact spanP.smul_mem _ (spanP.add_mem (spanP.smul_mem _ (ih _)) (spanP.smul_mem _ (ih _)))

def up := ofRealCLM.compLeftContinuousCompact ↥seg
theorem poly_mem (p : Polynomial ℝ) :
    lift2 (up (Polynomial.toContinuousMapOnAlgHom seg p)) ∈ spanP := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add];exact spanP.add_mem hp hq
  | monomial n a =>
    have he : up (Polynomial.toContinuousMapOnAlgHom seg (Polynomial.monomial n a)) =
        (a:ℂ) • xp n 0 := by
      apply ContinuousMap.ext;intro x
      change ((Polynomial.eval (x:ℝ) (Polynomial.monomial n a):ℝ):ℂ) =
        (a:ℂ)*(((x:ℝ):ℂ)^n*P 0 x)
      simp [Polynomial.eval_monomial,P]
    rw [he,map_smul];exact spanP.smul_mem _ (xp_mem _ _)

theorem full_span : spanPᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  change v=0
  have hr (g : C(↥seg,ℝ)) : ⟪lift2 (up g),v⟫=0 := by
    have h : g ∈ closure (Set.range (Polynomial.toContinuousMapOnAlgHom seg)) := by
      rw [←polynomialFunctions_coe,←Subalgebra.topologicalClosure_coe]
      exact continuousMap_mem_polynomialFunctions_closure _ _ g
    refine closure_minimal (t:={f : C(↥seg,ℝ) | ⟪lift2 (up f),v⟫=0}) ?_
      (isClosed_eq ((lift2.continuous.comp up.continuous).inner continuous_const) continuous_const) h
    rintro _ ⟨p,rfl⟩
    exact (spanP.mem_orthogonal v).mp hv _ (poly_mem p)
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  have hd : DenseRange lift2 := ContinuousMap.toLp_denseRange ℂ volume ℂ (by simp)
  refine hd.induction_on (p:=fun w => ⟪w,v⟫=0) v
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_
  intro g
  let f := reCLM.compLeftContinuousCompact ↥seg g
  let r := imCLM.compLeftContinuousCompact ↥seg g
  have he : g=up f+I • up r := by
    apply ContinuousMap.ext;intro x
    change g x=↑(g x).re+I*↑(g x).im
    rw [mul_comm,re_add_im]
  rw [he,map_add,map_smul,inner_add_left,inner_smul_left,hr,hr,mul_zero,add_zero]
end CMP6.Fourier
