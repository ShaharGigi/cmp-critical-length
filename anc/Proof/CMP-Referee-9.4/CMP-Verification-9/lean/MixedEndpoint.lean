import EndpointShift
import AnalyticRange
open Complex CMP6 CMP6.Fourier
open scoped ComplexConjugate ComplexInnerProductSpace
noncomputable section
namespace CMP7
set_option maxHeartbeats 1300000
variable {a b m : ℕ} {u : ℝ} {w : ℝ → ℂ}

theorem unwind (hw : Continuous w) (hu : u ≠ 0)
    (hL : Jet (a+1) w) (hR : Jet b (shift u w)) :
    ∃ q, Continuous q ∧ Jet (a+b+1) q ∧ run u q b=w := by
  induction b generalizing w a with
  | zero => exact ⟨w,hw,hL,rfl⟩
  | succ b ih =>
    have hc := back_cont hw u
    have h0 : moment 0 (back u w)=0 :=
      right_zero (shift_cont hw u) (-u) (hR 0 (by omega))
    have h1 : Jet (a+1+1) (back u w) :=
      gain hc hu h0 (by rw [back_inv hw];exact hL)
    have h2 : Jet b (shift u (back u w)) := by
      rw [back_shift];exact lose (shift_cont hw _) _ hR
    obtain ⟨q,hq,hj,he⟩ := ih hc h1 h2
    refine ⟨q,hq,by rwa [show a+b.succ+1=a+1+b+1 by omega],?_⟩
    rw [run,he,back_inv hw]

theorem nontrivial_preimage {q : ℝ → ℂ} (hq : Continuous q)
    (h : Jet (a+b+1) q) (hw : ∃ z, transform (run u q b) z ≠ 0) :
    ∃ z, transform q z ≠ 0 := by
  obtain ⟨z,hz⟩ := hw
  have h0 (i : ℕ) (hi : i ≤ b) : moment 0 (run u q i)=0 :=
    vanishes hq u (a+b) (fun j hj => h j (by omega)) i 0 (by omega)
  have hn : z ≠ 0 := by
    intro he
    apply hz
    rw [he]
    simpa [transform,kernel,moment,P] using h0 b le_rfl
  refine ⟨z,fun he => hz ?_⟩
  have step (i : ℕ) (hi : i ≤ b) : transform (run u q i) z=0 := by
    induction i with
    | zero => exact he
    | succ j ih =>
      have hh := multiplier (run_cont hq u j) (h0 j (by omega)) u z
      rw [ih (by omega),mul_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left (ofReal_ne_zero.mpr hn)
  exact step b le_rfl

theorem endpoint_of_tail (hp : TailPositive a b u) (hu : u ≠ 0)
    (hw : Continuous w) (hn : ∃ z, transform w z ≠ 0)
    (hL : Jet (a+1) w) (hR : Jet b (shift u w)) :
    Jet a (advance u w) ∧ Jet (b+1) (shift u (advance u w)) ∧
      0 < (∫ t in (-1:ℝ)..1, w t * conj (advance u w t)).re := by
  refine ⟨lose hw u hL,move_right hw hu (hL 0 (by omega)) hR,?_⟩
  obtain ⟨q,hq,hj,he⟩ := unwind hw hu hL hR
  have ht := moment_tail hp hq (nontrivial_preimage hq hj (by rwa [he]))
    (fun i hi => hj i (by omega))
  rwa [run,he] at ht

-- The two spaces of confluent Fourier sections live in actual complex L².
def sectionSpace (a b : ℕ) (u : ℝ) : Submodule ℂ Space :=
  Submodule.span ℂ (Set.range (fun i : Fin a => lift2 (leg i))) ⊔
  Submodule.span ℂ (Set.range (fun i : Fin b =>
    lift2 (cut (shift (-u) (P i)) (shift_cont (contP i) _))))

theorem section_orth (hw : Continuous w) (hL : Jet a w) (hR : Jet b (shift u w)) :
    lift2 (cut w hw) ∈ (sectionSpace a b u)ᗮ := by
  let v := lift2 (cut w hw)
  let K := LinearMap.ker (innerSL ℂ v).toLinearMap
  have key (z : Space) : z ∈ K ↔ ⟪z,v⟫=0 := by
    change ⟪v,z⟫=0 ↔ _
    constructor <;> intro h <;> rw [←inner_conj_symm,h,map_zero]
  rw [Submodule.mem_orthogonal]
  suffices h : sectionSpace a b u ≤ K from fun z hz => (key z).mp (h hz)
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i,rfl⟩
    apply (key _).mpr;dsimp only
    unfold v
    rw [ip_leg]
    exact hL i i.isLt
  rintro _ ⟨i,rfl⟩
  apply (key _).mpr;dsimp only
  unfold v
  rw [ip]
  have he (t : ℝ) : w t*conj (shift (-u) (P i) t)=P i t*shift u w t := by
    simp only [shift,kernel,map_mul,realP,←Complex.exp_conj,ofReal_neg,conj_I,
      conj_ofReal,map_neg,neg_mul,mul_neg,neg_neg]
    ring
  simp_rw [he]
  exact hR i i.isLt

theorem section_nontrivial (hw : Continuous w) (hn : lift2 (cut w hw) ≠ 0) :
    ∃ z, transform w z ≠ 0 := by
  by_contra! hh
  have he : transform w=0 := funext hh
  have hm (i : ℕ) : moment i w=0 := by
    apply jet_moments hw i _ i le_rfl
    intro j _
    have he0 (k : ℕ) : iteratedDeriv k (transform w) = 0 := by
      induction k with
      | zero => rw [iteratedDeriv_zero,he]
      | succ k ih =>
        rw [iteratedDeriv_succ,ih]
        funext z;exact (hasDerivAt_const z (0:ℂ)).deriv
    rw [he0];rfl
  have hz := legendre_parseval hw hw
  have hx : quadrature w w=0 := by funext i;simp [quadrature,hm]
  rw [hx] at hz
  have hu := hasSum_zero.unique hz
  rw [energy,←ip hw hw,inner_self_eq_norm_sq_to_K] at hu
  change 0=2*((↑‖lift2 (cut w hw)‖ : ℂ)^2).re at hu
  rw [←ofReal_pow,ofReal_re] at hu
  exact (mul_pos (by norm_num : (0:ℝ)<2) (pow_pos (norm_pos_iff.mpr hn) 2)).ne hu
end CMP7
