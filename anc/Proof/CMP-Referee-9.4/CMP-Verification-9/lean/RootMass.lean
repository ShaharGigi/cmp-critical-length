import Finish
import RootData
open Real Audit
noncomputable section
namespace CMP6
set_option maxHeartbeats 850000
variable {a b : ℕ}

theorem root_rule (a : ℕ) : HasSum (fun t : Roots a => D a/(t:ℝ)^2) 1 := by
  let K := ↥(lp (fun _ : ℕ => ℝ) 2)
  let e : HilbertBasis ℕ ℝ K := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ K)
  obtain ⟨A,_,hc⟩ := construct e a
  exact A.mass_sum hc

theorem parity (t : ℝ) (a : ℕ) : sph (-t) a = (-1:ℝ)^a*sph t a := by
  unfold sph;rw [neg_pow, mul_assoc];simp only [coeff,neg_sq]

def reflect (t : Roots a) : Roots a :=
  ⟨-(t:ℝ),neg_ne_zero.mpr t.property.1,by rw [parity,t.property.2,mul_zero]⟩

theorem half_mass (f : ℕ → Roots a) (hin : Function.Injective f)
    (hn : ∀ j, (f j:ℝ)<0) :
    Summable (fun j => D a/(f j:ℝ)^2) ∧ (∑' j, D a/(f j:ℝ)^2) ≤ 1/2 := by
  let r := Sum.elim f (fun i => reflect (f i))
  have hr : Function.Injective r := by
    rintro (i|i) (j|j) h
    · exact congrArg _ (hin h)
    · have he : (f i:ℝ) = -(f j:ℝ) := congrArg Subtype.val h
      linarith [hn i,hn j]
    · have he : -(f i:ℝ) = (f j:ℝ) := congrArg Subtype.val h
      linarith [hn i,hn j]
    have he : -(f i:ℝ) = -(f j:ℝ) := congrArg Subtype.val h
    exact congrArg _ (hin (Subtype.ext (neg_injective he)))
  let m := fun t : Roots a => D a/(t:ℝ)^2
  have hp := dp a
  have hh : HasSum m 1 := root_rule a
  have hs := hh.summable.comp_injective hr
  have ht := Summable.tsum_le_tsum_of_inj r hr (fun _ _ => by unfold m;positivity)
    (fun _ => le_rfl) hs hh.summable
  erw [hh.tsum_eq,Summable.tsum_sum (hs.comp_injective Sum.inl_injective)
    (hs.comp_injective Sum.inr_injective)] at ht
  simp only [Function.comp_apply,m,r,Sum.elim_inl,Sum.elim_inr,reflect,neg_sq] at ht
  exact ⟨hh.summable.comp_injective hin, by linarith⟩

def scale (a : ℕ) (x d : ℝ) := D a*(x-d)/d^3
theorem scale_pos (x d : ℝ) (hd : 0 < d) (ht : d < x) : 0 < scale a x d :=
  div_pos (mul_pos (dp _) (sub_pos.mpr ht)) (pow_pos hd _)

theorem reverse_mass (hb : 2 ≤ b) (x d : ℝ) (hd : 0 < d) (ht : d < x)
    (hg : d ≤ π*g b) (hs : d ≤ sig b*x) (hD : d ≤ sig b*(2*D a))
    (f : ℕ → Roots a) (hin : Function.Injective f) (hn : ∀ j, (f j:ℝ)<0) :
    Summable (fun j => wt x (f j)/scale a x d) ∧
      (∑' j, wt x (f j)/scale a x d) ≤ mirror b := by
  have hx := hd.trans ht
  have ht' := sub_pos.mpr ht
  have hu := scale_pos (a:=a) x d hd ht
  have hp := dp a
  have hc (j : ℕ) : 0 ≤ wt x (f j)/scale a x d ∧
      wt x (f j)/scale a x d ≤ D a/(f j:ℝ)^2/scale a x d := by
    rw [wt]
    have hh : 1 ≤ lam x (f j) := (le_sub_self_iff _).mpr (div_nonpos_of_nonneg_of_nonpos hx.le (hn j).le)
    have hi : 0 ≤ s x (f j) := inv_nonneg.mpr (by linarith)
    have hj : s x (f j) ≤ 1 := inv_le_one_of_one_le₀ hh
    exact ⟨by positivity, div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hi hj)) hu.le⟩
  have hh := half_mass f hin hn
  have ha := hh.1.div_const (scale a x d)
  have hw := Summable.of_nonneg_of_le (fun i => (hc i).1) (fun i => (hc i).2) ha
  refine ⟨hw, (hw.tsum_le_tsum (fun i => (hc i).2) ha).trans ?_⟩
  rw [tsum_div_const]
  apply (div_le_div_of_nonneg_right hh.2 hu.le).trans
  rw [show 1/2/scale a x d=1/(2*D a)*(d^3/(x-d)) by unfold scale;field_simp;ring]
  apply mirror_bound b x d (x-d) (2*D a) _ hd ht' (by positivity) rfl _ hs hD le_rfl
  linarith [mul_le_mul_of_nonneg_right (show π ≤ 22/7 by linarith [pi_lt_d4]) (gp hb).le]

theorem forward_mass (hb : 2 ≤ b) (x d : ℝ) (hd : 0 < d) (ht : d < x)
    (hg : d ≤ π*g b) (hs : d ≤ sig b*x) (r : ℝ) (hr : 0 < r)
    (t : Roots a) (he : π*r ≤ (t:ℝ)-x) :
    0 ≤ wt x t/scale a x d ∧ wt x t/scale a x d ≤ a₃ b/r^3+a₂ b/r^2 := by
  have hx := hd.trans ht
  have hδ := (mul_pos pi_pos hr).trans_le he
  have hp := dp a
  have ht' := sub_pos.mpr ht
  have hh : d*r ≤ g b*((t:ℝ)-x) := by
    linarith [mul_le_mul_of_nonneg_right hg hr.le,mul_le_mul_of_nonneg_left he (gp hb).le]
  rw [weight_eq,scale,show D a*(t:ℝ)/(t-x)^3/(D a*(x-d)/d^3) =
      (x/(t-x)^3+1/(t-x)^2)*(d^3/(x-d)) by field_simp;ring]
  exact ⟨by positivity,root_mass b _ _ _ _ _ hd ht' hδ hr hs rfl hh⟩
end CMP6
