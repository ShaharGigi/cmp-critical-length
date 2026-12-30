import OscExact
open Complex Polynomial CMP6.Fourier CMP7 CMP8
open scoped ContDiff
noncomputable section
namespace Osc
set_option maxHeartbeats 1250000


open Matrix
variable {m r : ℕ}

theorem changedEntry (hr : 2 ≤ r) (hm : r ≤ m+1)
    (A : Sq r) (ha : ∀ i j, A i j =
      if i.val+j.val=0 then 0 else ((2*m+1).descFactorial (i.val+j.val):ℂ)) :
    A.det ≠ 0 := by
  rw [←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,
      ←Matrix.mulVec_injective_iff_isUnit]
  suffices ∀ v, A *ᵥ v = 0 → v=0 by
    intro v w he
    exact sub_eq_zero.mp (this _ (by rw [mulVec_sub,he,sub_self]))
  intro v hv
  let h := 2*m+1
  let o : Fin r := ⟨0,by omega⟩
  let B := fall h r
  have ev (i : Fin r) : (B *ᵥ v) i = if i=o then v o else 0 := by
    have step (j : Fin r) : B i j * v j = A i j * v j +
        (if j=o then (if i=o then v o else 0) else 0) := by
      rw [ha]
      by_cases he : i.val+j.val=0
      · have hi : i=o := Fin.ext (by dsimp [o]; omega)
        have hj : j=o := Fin.ext (by dsimp [o]; omega)
        subst i;subst j;simp [B,fall,o]
      rw [if_neg he]
      have aux : i ≠ o ∨ j ≠ o := by
        by_cases hi : i=o
        · right; intro hj; rw [hi,hj] at he;exact he rfl
        exact Or.inl hi
      rcases aux with hi|hj
      · simp [B,fall,h,hi]
      · simp [B,fall,h,hj]
    change ∑ j, B i j * v j = _
    simp_rw [step]
    rw [Finset.sum_add_distrib,show ∑ j, A i j*v j=0 from congrFun hv i]
    simp
  suffices v o=0 by
    apply Matrix.mulVec_injective_iff_isUnit.mpr (fall_unit hm)
    rw [mulVec_zero]
    funext i
    rw [ev i,this,ite_self];rfl
  let Q : ℂ[X] := ∑ j : Fin r, C (v j)*descPochhammer ℂ j.val
  have loQ : Q.natDegree ≤ r-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by rw [descPochhammer_natDegree]; omega)
  have hz : Q.eval 0 = v o := by
    simp only [Q,eval_finset_sum,eval_mul,eval_C,descPochhammer_eval_zero,
      show ∀ i : Fin r, i.val=0 ↔ i=o from fun i => by simp [o,Fin.ext_iff],
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  let x (i : Fin r) : ℂ := ↑(h-i.val)
  have hi (i : Fin r) : Q.eval (x i) = if i=o then v o else 0 := by
    have hh : Q.eval (x i) * (h.descFactorial i.val:ℂ) = (B *ᵥ v) i := by
      simp only [Q,x,eval_finset_sum,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
        Finset.sum_mul,mulVec,dotProduct,B,fall]
      apply Finset.sum_congr rfl
      intro j _
      have e := Nat.descFactorial_mul_descFactorial (n:=h) (Nat.le_add_right i.val j.val)
      rw [Nat.add_sub_cancel_left] at e
      rw [mul_assoc,←Nat.cast_mul,e,mul_comm]
    rw [ev] at hh
    by_cases e : i=o
    · subst i;simpa [o] using hh
    rw [if_neg e] at hh ⊢
    exact (mul_eq_zero.mp hh).resolve_right (by
      exact Nat.cast_ne_zero.mpr (mt Nat.descFactorial_eq_zero_iff_lt.mp (by dsimp [h];omega)))
  let T := Finset.univ.erase o
  let L : ℂ[X] := ∏ i ∈ T, (X - C (x i))
  have loL : L.natDegree ≤ r-1 := by
    apply (natDegree_prod_le _ _).trans
    simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one,T,
      Finset.card_erase_of_mem (Finset.mem_univ o),Finset.card_univ,Fintype.card_fin]
    simp
  have hx : Function.Injective x := by
    intro i j hij
    unfold x at hij
    have eq := Nat.cast_injective (R:=ℂ) hij
    exact Fin.ext (by dsimp [h] at eq;omega)
  have eq : C (L.eval (x o))*Q - C (v o)*L = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
    · intro i
      rw [eval_sub,eval_mul,eval_mul,eval_C,eval_C,hi]
      split_ifs with hio
      · rw [hio,mul_comm,sub_self]
      have hh : L.eval (x i) = 0 := by
        rw [show L=∏ j ∈ T,(X - C (x j)) from rfl,eval_prod]
        exact Finset.prod_eq_zero (show i ∈ T from Finset.mem_erase.mpr
          ⟨hio,Finset.mem_univ _⟩) (by simp)
      rw [hh,mul_zero,mul_zero,sub_self]
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (lt_of_le_of_lt
      (max_le ((natDegree_C_mul_le _ _).trans loQ) ((natDegree_C_mul_le _ _).trans loL)) (by omega))
  have hl : ‖L.eval (x o)‖ < ‖L.eval 0‖ := by
    simp only [L,eval_prod,eval_sub,eval_X,eval_C,norm_prod]
    have pos (i : Fin r) (ht : i ∈ T) : 0 < i.val := by
      have e := (Finset.mem_erase.mp ht).1
      exact Nat.pos_of_ne_zero (fun hh => e (Fin.ext hh))
    have left (i : Fin r) : x o - x i = (i.val:ℂ) := by
      simp [x,o,Nat.cast_sub (show i.val ≤ h by dsimp [h];omega)]
    apply Finset.prod_lt_prod_of_nonempty
    · intro i ht
      rw [left,norm_pos_iff,Nat.cast_ne_zero]
      exact (pos i ht).ne'
    · intro i _
      rw [left,zero_sub,norm_neg]
      unfold x
      rw [Complex.norm_natCast,Complex.norm_natCast]
      exact_mod_cast (show i.val < h-i.val by dsimp [h];omega)
    exact ⟨⟨1,by omega⟩,Finset.mem_erase.mpr ⟨by simp [o,Fin.ext_iff],Finset.mem_univ _⟩⟩
  have he := congrArg (eval (0:ℂ)) eq
  rw [eval_sub,eval_mul,eval_mul,eval_C,eval_C,hz,eval_zero,mul_comm (v o),←sub_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (fun h => hl.ne (congrArg norm h)))
end Osc
