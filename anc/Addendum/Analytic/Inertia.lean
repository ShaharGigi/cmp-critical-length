import Imports
import Mathlib.Tactic.LinearCombination
open scoped RealInnerProductSpace
noncomputable section
namespace SplitTest
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Z : Type} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
set_option maxHeartbeats 1000000

-- A full set of negative directions makes its form-orthogonal complement positive.
theorem positive_complement (L : H →ₗ[ℝ] H) (P : H →ₗ[ℝ] Z) (W : Z →ₗ[ℝ] H)
    (sym : ∀ u v, ⟪L u,v⟫ = ⟪u,L v⟫)
    (pos : ∀ v, P v = 0 → v ≠ 0 → 0 < ⟪L v,v⟫)
    (neg : ∀ z, z ≠ 0 → ⟪L (W z),W z⟫ < 0)
    (y : H) (hy : y ≠ 0) (orth : ∀ z, ⟪L (W z),y⟫ = 0) :
    0 < ⟪L y,y⟫ := by
  have inj : Function.Injective (P.comp W) := by
    intro u v h
    by_contra he
    have hn := neg (u-v) (sub_ne_zero.mpr he)
    have hw : W (u-v) ≠ 0 := by
      intro hw
      simp [hw] at hn
    exact not_lt_of_ge (pos _ (by rw [map_sub,map_sub,show P (W u) = P (W v) from h,sub_self]) hw).le hn
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective.mp inj) (P y)
  change P (W z) = P y at hz
  by_cases h : z=0
  · subst z
    exact pos _ (by simpa using hz.symm) hy
  have nz := neg z h
  have hdiff : y-W z ≠ 0 := by
    intro hdiff
    have he := orth z
    rw [sub_eq_zero.mp hdiff] at he
    exact nz.ne he
  have hp := pos (y-W z) (by rw [map_sub,hz,sub_self]) hdiff
  have ho : ⟪L y,W z⟫ = 0 := by rw [sym,real_inner_comm,orth]
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,ho,orth] at hp
  linarith

theorem move_pow (L : H →ₗ[ℝ] H) (sym : ∀ u v, ⟪L u,v⟫ = ⟪u,L v⟫)
    (n : ℕ) (x y : H) : ⟪(L^n) x,y⟫ = ⟪x,(L^n) y⟫ := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,sym,ih]
    rw [←Module.End.mul_apply, ←pow_succ, ←pow_succ']

-- The b-dimensional Green space is spanned by U^(i+2) e, where U=L^{-1}.
theorem cancel_powers (L U : H →ₗ[ℝ] H) (inv : ∀ u, L (U u)=u)
    (n : ℕ) (x : H) : (L^n) ((U^n) x)=x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ' U,Module.End.mul_apply,Module.End.mul_apply,inv,ih]

theorem krylov (L U : H →ₗ[ℝ] H) (sym : ∀ u v, ⟪L u,v⟫ = ⟪u,L v⟫)
    (inv : ∀ u, L (U u)=u) (e f : H) (b : ℕ)
    (tail : ∀ j < b, ⟪(L^j) e,f⟫=0) (i : Fin b) :
    ⟪L ((U^(i.val+2)) e),(L^b) f⟫=0 := by
  rw [pow_succ' U (i.val+1),Module.End.mul_apply,inv,←move_pow L sym]
  have he : b = (b-(i.val+1))+(i.val+1) := by omega
  calc
    _ = ⟪(L^(b-(i.val+1))) ((L^(i.val+1)) ((U^(i.val+1)) e)),f⟫ := by
      rw [←Module.End.mul_apply (L^(b-(i.val+1))) (L^(i.val+1)),←pow_add,←he]
    _ = 0 := by rw [cancel_powers L U inv,tail _ (by omega)]

theorem green_positive (L U : H →ₗ[ℝ] H) (P : H →ₗ[ℝ] Z) (W : Z →ₗ[ℝ] H)
    (sym : ∀ u v, ⟪L u,v⟫ = ⟪u,L v⟫)
    (inv : ∀ u, L (U u)=u) (inj : Function.Injective L)
    (pos : ∀ v, P v = 0 → v ≠ 0 → 0 < ⟪L v,v⟫)
    (neg : ∀ z, z ≠ 0 → ⟪L (W z),W z⟫ < 0)
    (e f : H) (hf : f ≠ 0) (b : ℕ)
    (tail : ∀ j < b, ⟪(L^j) e,f⟫=0)
    (spanW : ∀ z, ∃ c : Fin b → ℝ, W z = ∑ i, c i • ((U^(i.val+2)) e)) :
    0 < ⟪(L^(2*b+1)) f,f⟫ := by
  have hi (n : ℕ) : (L^n) f ≠ 0 := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply]
      intro he
      exact ih (inj (he.trans (map_zero L).symm))
  rw [show 2*b+1 = b+(1+b) by omega,pow_add,pow_add,Module.End.mul_apply,
    Module.End.mul_apply,pow_one,move_pow L sym]
  apply positive_complement L P W sym pos neg _ (hi _)
  intro z
  obtain ⟨c,hc⟩ := spanW z
  rw [hc,map_sum,sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,real_inner_smul_left,krylov L U sym inv e f b tail i,mul_zero]

theorem energy_null (u v r w : H) (hp : w=v+u) (hm : r=v-u) (ho : ⟪w,r⟫=0) :
    ‖v‖^2=‖u‖^2 := by
  rw [hp,hm,inner_add_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm v u] at ho
  linarith

end SplitTest
