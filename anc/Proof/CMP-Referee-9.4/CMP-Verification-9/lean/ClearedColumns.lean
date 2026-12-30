import BoundaryWave
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

open intervalIntegral
abbrev Idx (r s : ℕ) := Fin r ⊕ Fin s
abbrev Poly (n : ℕ) := ↥(degreeLT ℂ n)
def col (r s : ℕ) (y : ℝ) : Idx r s → Fn :=
  Sum.elim (fun i => P i) (fun j => shift (-y) (P j))
variable {r s n : ℕ} {y : ℝ} {p q : ℂ[X]}
theorem col_cont (i : Idx r s) : Continuous (col r s y i) := by
  cases i with
  | inl i => exact contP _
  | inr j => exact shift_cont (contP _) _

theorem leg_small (i : Fin n) : low n (pol i) :=
  lt_of_lt_of_le (low_leg i) (WithBot.coe_le_coe.mpr i.isLt)

theorem leg_shift (a : ℝ) (i : ℕ) : shifted a (pol i)=shift (-a) (P i) := by
  funext t
  simp only [shifted,shift,Pev,eval_pol]
theorem leg_zero (i : ℕ) : shifted 0 (pol i)=P i := by
  rw [leg_shift];funext t;simp [shift,kernel]

theorem lift_wave (a : ℝ) (k : ℕ) (hp : low n p) (hq : low n q) :
    ∃ u v, low (k+n) u ∧ low (k+n) v ∧ weight a k (wave p q)=wave u v := by
  refine ⟨_,_,low_times a k hp,low_times a k hq,?_⟩
  funext t
  simp only [wave,term,weight,Pev,Pi.add_apply,eval_mul,eval_pow,eval_X,eval_C,eval_sub]
  ring

theorem column_rep (i : Idx r s) (y : ℝ) :
    ∃ u v : Poly (r+s), clearJet r s y (transform (col r s y i))=wave u.val v.val := by
  have H : ∃ u v, low (r+s) u ∧ low (r+s) v ∧
      clearJet r s y (transform (col r s y i))=wave u v := by
    cases i with
    | inl i =>
      obtain ⟨u,v,hu,hv,h⟩ := wave_exists 0 (leg_small i)
      rw [leg_zero] at h
      have he (f : Fn) : clearJet r s y f=weight y s (weight 0 r f) := by
        funext t;unfold clearJet weight;ring
      rw [he,show col r s y (.inl i)=P i from rfl,h,Nat.add_comm r s]
      exact lift_wave y s hu hv
    | inr i =>
      obtain ⟨u,v,hu,hv,h⟩ := wave_exists y (leg_small i)
      rw [leg_shift] at h
      rw [clearJet,show col r s y (.inr i)=shift (-y) (P i) from rfl,h]
      exact lift_wave 0 r hu hv
  obtain ⟨u,v,hu,hv,h⟩ := H
  exact ⟨⟨u,mem_degreeLT.mpr hu⟩,⟨v,mem_degreeLT.mpr hv⟩,h⟩

def dens (y : ℝ) (c : Idx r s → ℂ) : Fn := ∑ i, c i • col r s y i
theorem dens_cont (c : Idx r s → ℂ) : Continuous (dens y c) := by
  rw [show dens y c=fun x => ∑ i, c i * col r s y i x by
    funext x;simp [dens,Finset.sum_apply]]
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (col_cont i)

theorem dens_transform (c : Idx r s → ℂ) (y z : ℝ) :
    transform (dens y c) z=∑ i, c i*transform (col r s y i) z := by
  simp only [transform,dens,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum (fun i _ =>
    ((kernel_cont z).mul (continuous_const.mul (col_cont i))).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [←intervalIntegral.integral_const_mul]
  congr 1;funext t;ring

def combine {ι : Type} [Fintype ι] (U : ι → Poly n) : (ι → ℂ) →ₗ[ℂ] Poly n where
  toFun c := ∑ i, c i • U i
  map_add' c d := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' x c := by simp [Finset.smul_sum,mul_smul]

theorem combined_eval {ι : Type} [Fintype ι] (U : ι → Poly n) (c : ι → ℂ) (t : ℝ) :
    Pev (combine U c).val t = ∑ i, c i * Pev (U i).val t := by
  simp only [Pev,combine,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,
    SetLike.val_smul,eval_finset_sum,eval_smul,smul_eq_mul]

theorem combo_rep (y : ℝ) (r s : ℕ) :
    ∃ A B : (Idx r s → ℂ) →ₗ[ℂ] Poly (r+s), ∀ c,
      clearJet r s y (transform (dens y c))=wave (A c).val (B c).val := by
  choose U V h using fun i : Idx r s => column_rep i y
  refine ⟨combine U,combine V,fun c => ?_⟩
  funext t
  simp only [clearJet,weight,dens_transform,wave,Pi.add_apply,term,combined_eval,
    Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e := congrFun (h i) t
  simp only [clearJet,weight,wave,Pi.add_apply,term] at e
  linear_combination c i * e
end CMP8
