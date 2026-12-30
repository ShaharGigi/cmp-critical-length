import CompactMode
import Lommel
open Real Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace CMP6
set_option maxHeartbeats 500000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {a : ℕ}

theorem coord_ext {ι : Type} (e : HilbertBasis ι ℝ H) {x y : H}
    (h : ∀ i, ⟪e i,x⟫ = ⟪e i,y⟫) : x=y := by
  apply e.repr.injective
  apply lp.ext
  funext i
  rw [e.repr_apply_apply,e.repr_apply_apply,h]

-- Index 0 represents order a+1. The row formulas use unweighted entries.
structure Jacobi (a : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  e : HilbertBasis ℕ ℝ H
  J : H →L[ℝ] H
  sym : ∀ u v, ⟪J u,v⟫ = ⟪u,J v⟫
  first : ∀ u, W a*⟪e 0,J u⟫ = ⟪e 1,u⟫/W (a+1)
  row : ∀ u i, W (a+i+1)*⟪e (i+1),J u⟫ =
    ⟪e i,u⟫/W (a+i) + ⟪e (i+2),u⟫/W (a+i+2)

namespace Jacobi
variable (A : Jacobi a H)
def L (x : ℝ) : H →ₗ[ℝ] H := LinearMap.id - x • A.J.toLinearMap
theorem apply_L (x : ℝ) (f : H) : A.L x f=f-x • A.J f := rfl
theorem symmetric (x : ℝ) (u v : H) : ⟪A.L x u,v⟫=⟪u,A.L x v⟫ := by
  simp only [apply_L,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,A.sym]

theorem forced (t : ℝ) :
    A.L t (wave A.e a t)=(t*sph t a/W a) • A.e 0 := by
  apply coord_ext A.e
  intro i
  rw [apply_L,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    orthonormal_iff_ite.mp A.e.orthonormal,wave_entry]
  cases i with
  | zero =>
    simp only [ite_true,component,Nat.add_zero,mul_one]
    apply mul_left_cancel₀ (wp a).ne'
    have hw := A.first (wave A.e a t)
    rw [wave_entry,component,mul_div_cancel_left₀ _ (wp _).ne'] at hw
    rw [mul_sub,←mul_assoc,←sq,ws,D,mul_left_comm (W a) t,hw,mul_div_cancel₀ _ (wp _).ne']
    linarith [rec_sph t a]
  | succ i =>
    have hw := A.row (wave A.e a t) i
    rw [wave_entry,wave_entry,component,component,mul_div_cancel_left₀ _ (wp _).ne',
      ←Nat.add_assoc a i 2,mul_div_cancel_left₀ _ (wp _).ne'] at hw
    simp only [component,Nat.succ_ne_zero,ite_false,mul_zero,←Nat.add_assoc]
    apply mul_left_cancel₀ (wp (a+i+1)).ne'
    rw [mul_sub,←mul_assoc,←sq,ws,D,mul_left_comm (W (a+i+1)) t,hw,mul_zero]
    linarith [rec_sph t (a+i+1)]

theorem cyclic (u : H) (r : ℝ) (he : A.J u = r • u) (h0 : ⟪A.e 0,u⟫=0) : u=0 := by
  have h1 : ⟪A.e 1,u⟫=0 := by
    have h := A.first u
    rw [he,real_inner_smul_right,h0,mul_zero,mul_zero,eq_comm,div_eq_zero_iff] at h
    exact h.resolve_right (wp _).ne'
  apply coord_ext A.e
  intro i
  rw [inner_zero_right]
  induction i using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more i ih ih' =>
    have h := A.row u i
    rw [he,real_inner_smul_right,ih',ih,mul_zero,mul_zero,zero_div,zero_add,eq_comm,
      div_eq_zero_iff] at h
    exact h.resolve_right (wp _).ne'

theorem trivial_kernel (u : H) (he : A.J u=0) : u=0 := by
  apply A.cyclic u 0 (by simp [he])
  let c (j : ℕ) := ⟪A.e j,u⟫ / W (a+j)
  have h (i : ℕ) : (c (2*i))^2=(c 0)^2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hy := A.row u (2*i)
      rw [he,inner_zero_right,mul_zero] at hy
      have hk : c (2*i+2) = -c (2*i) := by
        unfold c
        rw [←Nat.add_assoc]
        linarith
      rw [Nat.mul_succ,hk,neg_sq,ih]
  have tend := (A.e.summable_inner_mul_inner u u).tendsto_atTop_zero
  have hs : Tendsto (fun i : ℕ => 2*i) atTop atTop :=
    tendsto_atTop_mono (fun i => show id i ≤ 2*i by simp only [id];omega) tendsto_id
  have lim := tend.comp hs
  have z : (c 0)^2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    apply Eventually.of_forall
    intro i
    simp only [Function.comp_apply,real_inner_comm (A.e _) u,←sq]
    rw [←h i]
    unfold c
    rw [div_pow,ws]
    exact div_le_self (sq_nonneg _) (by unfold D; linarith [Nat.cast_nonneg (α:=ℝ) (a+2*i)])
  have hz : c 0=0 := by nlinarith
  exact (div_eq_zero_iff.mp hz).resolve_right (wp _).ne'

theorem pole_of_mode (u : H) (hu : u ≠ 0) (r : ℝ) (hr : r ≠ 0)
    (he : A.J u=r • u) : sph r⁻¹ a=0 := by
  have h0 : ⟪A.e 0,u⟫ ≠ 0 := fun hz => hu (A.cyclic u r he hz)
  have hz : A.L r⁻¹ u=0 := by rw [apply_L,he,inv_smul_smul₀ hr,sub_self]
  have h := A.symmetric r⁻¹ (wave A.e a r⁻¹) u
  rw [forced,hz,inner_zero_right,real_inner_smul_left] at h
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_right h0)).resolve_right
    (wp _).ne')).resolve_left (inv_ne_zero hr)

theorem inverse_entry (t : ℝ) (ht : t ≠ 0) (hz : sph t a ≠ 0)
    (v : H) (hv : A.L t v = A.e 0) :
    ⟪A.e 0,v⟫ = D a/t*sph t (a+1)/sph t a := by
  have h := A.symmetric t (wave A.e a t) v
  rw [forced,hv,real_inner_smul_left,real_inner_comm (A.e 0),wave_entry,component,
    Nat.add_zero] at h
  have hp := wp a
  rw [←ws,←mul_right_inj' (show t*sph t a/W a ≠ 0 by positivity),h]
  field_simp
  ring
end Jacobi
end CMP6
