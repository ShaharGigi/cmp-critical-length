import Transfer
import Mathlib.Tactic.LinearCombination
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Next75
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {I J : Type} [Fintype I] [Fintype J]

theorem angular (u : ℝ) :
    (1-u^2)*(1+u)^2 ≤ 27/16 := by
  have h : 0 ≤ (2*u-1)^2*(4*(u+3/2)^2+2) := by positivity
  linarith

theorem moment_defect (A D T N z : ℝ) (hn : 0 < N)
    (hz : z^2 < 1) (tri : A ≤ (1+|z|)^2*T)
    (balance : T-N ≤ (1-z^2)*D) (hm : 320*N < 293*T) :
    A/20 < D := by
  have hT : 0 < T := by linarith
  have h : (1-z^2)*A ≤ 27/16*T := by
    apply (mul_le_mul_of_nonneg_left tri (sub_nonneg.mpr hz.le)).trans
    rw [←mul_assoc]
    have ha := angular |z|
    rw [sq_abs] at ha
    exact mul_le_mul_of_nonneg_right ha hT.le
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hz.le)
  linarith

theorem transfer_pole (x β : I → ℝ) (z : ℝ) (U W : H)
    (hn : ∀ i, x i ≠ z) (hx : ∀ i, (x i)^2 ≤ 1)
    (hz : z^2 < 1) (hp : ∀ i, 0 ≤ β i)
    (ha : ‖W-z • U‖^2 = ∑ i, β i)
    (hb : ⟪W-z • U,U⟫ = ∑ i, β i / (x i - z))
    (hU : U ≠ 0)
    (hm : 320*‖U‖^2 < 293*‖W‖^2) :
    ‖W-z • U‖^2 / 20 < (∑ i, β i / (x i-z)^2)-‖U‖^2 := by
  have he : ‖W‖^2 = ‖W-z • U‖^2 + 2*z*⟪W-z • U,U⟫ + z^2*‖U‖^2 := by
    rw [norm_sub_sq_real,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
        real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have h := Audit75.centered x β z _ _ _ _ hn ha hb he
  refine moment_defect _ _ (‖W‖^2) (‖U‖^2) z
    (sq_pos_of_pos (norm_pos_iff.mpr hU)) hz ?_ ?_ hm
  · rw [←mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,add_mul,one_mul]
    have h' : ‖U‖ ≤ ‖W‖ := by nlinarith [norm_nonneg W,sq_nonneg ‖U‖]
    exact add_le_add_left (mul_le_mul_of_nonneg_left h' (abs_nonneg z)) _
  · rw [h]
    have h0 : 0 ≤ ∑ i, β i * (1-x i^2) / (x i-z)^2 := (sum_nonneg fun i _ =>
      div_nonneg (mul_nonneg (hp i) (sub_nonneg.mpr (hx i))) (sq_nonneg _))
    linarith

-- At the first crossing of the constrained Rayleigh quotient through one,
-- (t+1)H annihilates the codimension-one kernel at the right endpoint.
theorem rayleigh (D : Submodule ℝ H) (T : H →ₗ[ℝ] H)
    (symm : ∀ u ∈ D, ∀ v ∈ D, ⟪T u,v⟫ = ⟪u,T v⟫)
    (minimal : ∀ f ∈ D, ‖f‖^2 ≤ ‖T f‖^2)
    (g : H) (hg : g ∈ D) (he : ‖T g‖^2 = ‖g‖^2)
    (v : H) (hv : v ∈ D) : ⟪T g + g, T v - v⟫ = 0 := by
  let b := ⟪T g,T v⟫ - ⟪g,v⟫
  let C := ‖T v‖^2 - ‖v‖^2
  have hc : 0 ≤ C := sub_nonneg.mpr (minimal v hv)
  let t := -b/(1+C)
  have eq : t*(1+C) = -b := div_mul_cancel₀ _ (by linarith)
  have q := minimal (g+t • v) (D.add_mem hg (D.smul_mem t hv))
  rw [map_add,map_smul,norm_add_sq_real,norm_add_sq_real,he,real_inner_smul_right,
    real_inner_smul_right,norm_smul,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs] at q
  have vq : 0 ≤ 2*t*b+t^2*C := by unfold b C; linarith
  have ht : t = 0 := by
    have heq := congrArg (fun u : ℝ => t*u) eq
    dsimp at heq
    nlinarith [mul_nonneg (sq_nonneg t) hc]
  rw [ht,zero_mul] at eq
  rw [inner_add_left,inner_sub_right,inner_sub_right,symm g hg v hv]
  unfold b at eq
  linarith

-- T is only used on D. For an unbounded multiplication operator an algebraic
-- linear extension off the domain suffices. r represents right evaluation.
theorem cross_zero (D V : Submodule ℝ H) (T : H →ₗ[ℝ] H)
    (L R : H →ₗ[ℝ] ℝ) (r : H) (hr : r ∈ V) (hr1 : R r ≠ 0)
    (rep : ∀ f ∈ V, ⟪r,f⟫ = R f)
    (division : ∀ f ∈ V, R f = 0 → ∃ v ∈ D, T v - v = f)
    (symm : ∀ u ∈ D, ∀ v ∈ D, ⟪T u,v⟫ = ⟪u,T v⟫)
    (minimal : ∀ f ∈ D, ‖f‖^2 ≤ ‖T f‖^2)
    (g : H) (hg : g ∈ D) (he : ‖T g‖^2 = ‖g‖^2)
    (hgV : T g + g ∈ V) (hne : T g + g ≠ 0) (left : L (T g + g) = 0) :
    L r = 0 := by
  let h := T g + g
  let z := R h/R r
  let w := h - z • r
  have hw : w ∈ V := V.sub_mem hgV (V.smul_mem _ hr)
  have hz : R w = 0 := by simp [w,z,div_mul_cancel₀ _ hr1]
  obtain ⟨v,hv,hq⟩ := division w hw hz
  have ho : ⟪h,w⟫ = 0 := hq ▸ rayleigh D T symm minimal g hg he v hv
  have h0 : w = 0 := by
    have heq : ‖w‖^2 = 0 := by
      rw [←real_inner_self_eq_norm_sq]
      calc
        ⟪w,w⟫ = ⟪h,w⟫ - z*⟪r,w⟫ := by rw [←real_inner_smul_left,←inner_sub_left]
        _ = 0 := by rw [ho,rep w hw,hz];ring
    exact norm_eq_zero.mp (by nlinarith)
  have ew : h = z • r := sub_eq_zero.mp h0
  have zn : z ≠ 0 := by intro hk; rw [hk,zero_smul] at ew;exact hne ew
  change L h = 0 at left
  rw [ew,map_smul,smul_eq_mul] at left
  exact (mul_eq_zero.mp left).resolve_left zn
end Next75
