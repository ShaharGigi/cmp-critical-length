import OscLeading
import OscGram
open Complex Polynomial CMP6.Fourier CMP7 CMP8
open scoped ContDiff
noncomputable section
namespace Osc
set_option maxHeartbeats 1250000


open Matrix CMP6
variable {m r s a : ℕ}

def constant (m r : ℕ) := (fall (2*m+1) r).det / ((odd m:ℂ)^r)

theorem mainDiagonal (he : s+r=2*m+2) :
    (block (frame m r) s 0).det =
      (block (fun j : Fin r => power (2*m+1) j.val) s 0).det / ((odd m:ℂ)^r) := by
  let A := block (frame m r) s 0
  let B := block (fun j : Fin r => power (2*m+1) j.val) s 0
  have ht : (A.submatrix id Fin.revPerm).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have h : i.val < j.val := hij
    simp only [A,submatrix_apply,id_eq,block,frame,stack,Fin.revPerm_apply,Fin.val_rev]
    exact phi_low m _ (by omega)
  have kt : (B.submatrix id Fin.revPerm).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have h : i.val < j.val := hij
    simp only [B,submatrix_apply,id_eq,block,jetPower,power,Fin.revPerm_apply,Fin.val_rev]
    rw [ofReal_zero,zero_pow (by omega : 2*m+1-(s+i.val+(r-(j.val+1)))≠0),mul_zero]
  have equal : (A.submatrix id Fin.revPerm).det =
      (B.submatrix id Fin.revPerm).det / ((odd m:ℂ)^r) := by
    rw [det_of_lowerTriangular _ ht,det_of_lowerTriangular _ kt]
    have aux : (odd m:ℂ)^r = ∏ _ : Fin r, (odd m:ℂ) := by simp
    rw [aux,←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [A,B,submatrix_apply,id_eq,block,frame,stack,jetPower,power,
      Fin.revPerm_apply,Fin.val_rev,show s+i.val+(r-(i.val+1))=2*m+1 by omega,
      Nat.sub_self,pow_zero,mul_one,Nat.descFactorial_self,jet0]
  rw [det_permute',det_permute',mul_div_assoc] at equal
  exact mul_left_cancel₀ (by simp : ((↑(Equiv.Perm.sign (Fin.revPerm (n:=r))):ℤ):ℂ) ≠ 0) equal

theorem exact_constant (he : s+r=2*m+2) : ctr m r s = constant m r := by
  rw [ctr,mainDiagonal he,fallDet he,constant]
  have h := scale_ne s r
  have ho := ofReal_ne_zero.mpr (odd_pos m).ne'
  field_simp
  ring

theorem constant_ne (hr : r ≤ m+1) : constant m r ≠ 0 := by
  have he : 2*m+2-r+r=2*m+2 := by omega
  rw [←exact_constant he]
  exact ctr_ne he

theorem fall_unit (hr : r ≤ m+1) : IsUnit (fall (2*m+1) r) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  intro h
  exact constant_ne hr (by rw [constant,h,zero_div])

theorem exact_identity (m r : ℕ) (hr : r ≤ m+1) (x : ℝ) :
    tau m r x = constant m r * (x:ℂ)^(r*(2*m+2-r)) *
      (D (m+1-r) r x / D (m+1-r) r 0) := by
  have he : 2*m+2-r+r = 2*m+2 := by omega
  have h := dictionary_cross (a:=m+1-r) (by omega) he x
  rw [exact_constant he] at h
  rw [←mul_div_assoc]
  exact (eq_div_iff (D0_ne _ _)).mpr h

theorem normalized (m r : ℕ) (hr : r ≤ m+1) {x : ℝ} (hx : x ≠ 0) :
    tau m r x / (constant m r * (x:ℂ)^(r*(2*m+2-r))) =
      D (m+1-r) r x / D (m+1-r) r 0 := by
  rw [exact_identity m r hr]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (constant_ne hr) (pow_ne_zero _ (ofReal_ne_zero.mpr hx)))
end Osc
