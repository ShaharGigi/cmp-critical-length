import HermiteMap

/-!
Reverse implication for §3.1 of CMP-Proof, draft 9.
The original proof needs only the implication from a nonsingular Gram
matrix to uniqueness. Here we check the converse for every square split.
-/

open Complex CMP6.Fourier CMP7 CMP8
open scoped ComplexInnerProductSpace
noncomputable section
namespace Referee
set_option maxHeartbeats 1800000
variable {n r s u v : ℕ} {y : ℝ} {q : ℝ → ℂ}

-- Multiplying P_j by the variable uses only P_{j+1} and P_{j-1}.
-- The invariant i+j<n tracks the last moment we are entitled to use.
theorem power_moment (hq : Continuous q) (h : Jet n q) (i j : ℕ) (hij : i+j<n) :
    moment j (mulU q i) = 0 := by
  induction i generalizing j with
  | zero =>
    simpa only [show mulU q 0=q by funext t;simp [mulU]] using h j (by omega)
  | succ i ih =>
    cases j with
    | zero =>
      simpa [moment,mulU,P,pow_succ',mul_assoc] using ih 1 (by omega)
    | succ j =>
      have he (t : ℝ) : P (j+1) t * mulU q (i+1) t =
          (2*(j:ℂ)+3)⁻¹ * (((j:ℂ)+2) * (P (j+2) t * mulU q i t) +
            ((j:ℂ)+1) * (P j t * mulU q i t)) := by
        have hj := nc j
        have hn : 2*(j:ℂ)+3 ≠ 0 := by exact_mod_cast (show 2*j+3 ≠ 0 by omega)
        rw [P.eq_3]
        unfold mulU
        rw [pow_succ];field_simp;ring
      have hc : Continuous (mulU q i) := (continuous_ofReal.pow _).mul hq
      unfold moment
      simp_rw [he]
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
          ((continuous_const.mul ((contP _).mul hc)).intervalIntegrable _ _)
          ((continuous_const.mul ((contP _).mul hc)).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
      change _ * (_ * moment (j+2) (mulU q i) + _ * moment j (mulU q i)) = 0
      rw [ih (j+2) (by omega),ih j (by omega),mul_zero,mul_zero,add_zero,mul_zero]

theorem moments_iff (hq : Continuous q) :
    Jet n (shift y q) ↔ vanish n y (transform q) := by
  refine ⟨?_,at_moments hq⟩
  intro h i hi
  have hh := power_moment (shift_cont hq y) h i 0 (by omega)
  have he (t : ℝ) : freq q i y t = I^i * (P 0 t * mulU (shift y q) i t) := by
    simp only [freq,mulU,shift,P,mul_pow]
    ring
  rw [transform_jet hq]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  exact mul_eq_zero_of_right _ hh

theorem test_of_free (hy : 0<y) (H : Free (r+s) (r+u) (s+v) y) :
    Test r s u v y := by
  intro c hL hR
  have hc : Continuous (dens y c) := dens_cont c
  have hz0 : shift 0 (dens y c) = dens y c := by funext t;simp [shift,kernel]
  have hz : both u v y (transform (dens y c)) :=
    ⟨(moments_iff hc).mp (by rw [hz0];exact hL), (moments_iff hc).mp hR⟩
  have hh := (cancel_clear (r:=r) (s:=s) hy.ne' (t_smooth hc) u v).mpr hz
  obtain ⟨A,B,hAB⟩ := combo_rep y r s
  rw [hAB] at hh
  obtain ⟨hA,_⟩ := H _ _ (val_low _) (val_low _) hh
  exact (base_bijective hy A B hAB).1 (by rw [map_zero];exact Subtype.ext hA)

theorem gram_of_test (σ : Idx r s ≃ Idx u v) (ht : Test r s u v y) :
    (gram (family r s y) (family u v y) σ).det ≠ 0 := by
  rw [←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_injective_iff_isUnit]
  intro c d h
  have hz : (gram (family r s y) (family u v y) σ).mulVec (c-d) = 0 := by
    rw [Matrix.mulVec_sub,h,sub_self]
  have ho : lift2 (cut (dens y (c-d)) (dens_cont _)) ∈ (sectionSpace u v y)ᗮ := by
    rw [dens_L2,←family_span]
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
    have he (i : Idx u v) : ⟪family u v y i, ∑ j, (c-d) j • family r s y j⟫ = 0 := by
      obtain ⟨k,rfl⟩ := σ.surjective i
      have hk := congrFun hz k
      simp only [Matrix.mulVec,dotProduct,gram,Matrix.of_apply,Pi.zero_apply] at hk
      simp_rw [inner_sum,inner_smul_right,mul_comm ((c-d) _)]
      exact hk
    simp only [sum_inner,inner_smul_left,he,mul_zero,Finset.sum_const_zero]
  obtain ⟨hl,hr⟩ := (jets_iff (dens_cont _)).mp ho
  exact sub_eq_zero.mp (ht _ hl hr)

theorem gram_iff_free (hy : 0<y) (σ : Idx r s ≃ Idx u v) :
    (gram (family r s y) (family u v y) σ).det ≠ 0 ↔
    Free (r+s) (r+u) (s+v) y :=
  ⟨fun hg => hermite_of_test hy (gram_test σ hg),fun hf => gram_of_test σ (test_of_free hy hf)⟩

theorem mixed_iff (a b : ℕ) (hy : 0<y) :
    (mixed a b y).det ≠ 0 ↔ Free (a+b+1) (2*a+1) (2*b+1) y := by
  unfold mixed
  rw [gram_iff_free hy]
  rw [show a+(b+1)=a+b+1 by omega,show a+(a+1)=2*a+1 by omega,
      show b+1+b=2*b+1 by omega]
end Referee
