import Correspondence
import GramBridge

/-! Endpoint and nonvacuity checks for revision 9. -/
open CMP6 CMP7 CMP8 CMP9 Complex
open scoped RealInnerProductSpace
noncomputable section
namespace Referee
set_option maxHeartbeats 1800000

variable {m r s a b : ℕ} {x : ℝ}

-- Given the canonical basis of real square-summable sequences, the Jacobi
-- hypotheses are inhabited and the tail itself contains a nonzero vector.
theorem realization (a b : ℕ) :
    ∃ A : Jacobi a SeqSpace, IsCompactOperator A.J ∧
      ∃ f : SeqSpace, f ≠ 0 ∧ ∀ i < b, ⟪A.e i,f⟫ = 0 := by
  let e : HilbertBasis ℕ ℝ SeqSpace :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ SeqSpace)
  obtain ⟨A,_,hc⟩ := construct e a
  refine ⟨A,hc,A.e b,A.e.orthonormal.ne_zero b,fun i hi => ?_⟩
  exact A.e.orthonormal.2 hi.ne

theorem all_tail (hb : 1 ≤ b) (ha : b ≤ a) (hx : 0 < x) (hu : x ≤ xi (a+b)) :
    TailPositive a b x := by
  by_cases h : b=1
  · exact fun A hc f hn hf => mixed_power (.inr h) hb rfl ha hx hu A hc f hn hf
  obtain ⟨z,hz,ht⟩ := all_admissible (a+b) a b rfl (by omega) ha
  exact fun A hc f hn hf => A.transfer hc hx (hu.trans hz) _ ⟨b,rfl⟩ f (ht A hc f hn hf)

-- Global complex coefficients are equivalent to the real function test.
theorem real_iff : Free (m+1) r s x ↔
    ∀ f : ℝ → ℝ, Textbook.space m f →
      (∀ j < r, iteratedDeriv j f 0 = 0) →
      (∀ j < s, iteratedDeriv j f x = 0) → f = 0 := by
  refine ⟨fun h _ hf => r_unique h (of_trig (space_iff.mp hf)),?_⟩
  intro h p q hp hq hv
  have hw : Member (m+1) (CMP8.wave p q) := ⟨p,q,hp,hq,rfl⟩
  apply wave_unique
  funext t
  change CMP8.wave p q t = 0
  by_contra ht
  let c := (CMP8.wave p q t)⁻¹
  have hs := member_scale c hw
  have aux (u : ℝ) (j : ℕ) (hz : iteratedDeriv j (CMP8.wave p q) u = 0) :
      iteratedDeriv j (reCLM ∘ (c • CMP8.wave p q)) u = 0 := by
    rw [real_derivs _ (member_smooth hs),d_scale (member_smooth hw),hz,mul_zero,map_zero]
  have he := h (reCLM ∘ (c • CMP8.wave p q)) (space_iff.mpr (to_trig (member_re hs)))
      (fun j hj => aux _ _ (hv.1 j hj)) (fun j hj => aux _ _ (hv.2 j hj))
  have h1 : ((CMP8.wave p q t)⁻¹ * CMP8.wave p q t).re=0 := congrFun he t
  rw [inv_mul_cancel₀ ht,one_re] at h1
  exact one_ne_zero h1

theorem mixed_real_iff (a b : ℕ) (hx : 0<x) :
    (mixed a b x).det ≠ 0 ↔
      ∀ f : ℝ → ℝ, Textbook.space (a+b) f →
        (∀ j < 2*a+1, iteratedDeriv j f 0 = 0) →
        (∀ j < 2*b+1, iteratedDeriv j f x = 0) → f = 0 :=
  (mixed_iff a b hx).trans real_iff

-- Even orders include an empty list of conditions at one endpoint.
theorem right_half (he : r+s=2*m+2) (hs : s ≤ r) (hx : 0<x) (hu : x ≤ xi m)
    (h : s ≠ 1) : Free (m+1) r s x := by
  by_cases h0 : s%2=0
  · have e := even_free (r/2) (s/2) hx
    convert e using 1 <;> omega
  have hh := all_hermite (a:=r/2) (b:=s/2) (by omega) (by omega) hx
    (by rw [show r/2+s/2=m by omega];exact hu)
  convert hh using 1 <;> omega

theorem at_length (he : r+s=2*m+2) :
    Free (m+1) r s (xi m) ↔ (r ≠ 1 ∧ s ≠ 1) := by
  have hx := (first m).1.1
  have hp : ¬Free (m+1) (2*m+1) 1 (xi m) :=
    fun h => (pure_iff m hx).mp h (first m).1.2
  constructor
  · intro hf
    constructor
    · intro hr
      rw [hr,show s=2*m+1 by omega] at hf
      exact hp (reverse_cut hf)
    intro hs
    rw [hs,show r=2*m+1 by omega] at hf
    exact hp hf
  rintro ⟨hr,hs⟩
  rcases le_total s r with h|h
  · exact right_half he h hx le_rfl hs
  exact reverse_cut (right_half (by omega) h hx le_rfl hr)

theorem endpoint_classification (he : r+s=2*m+2) :
    (∀ f : ℝ → ℝ, Textbook.space m f →
      (∀ j < r, iteratedDeriv j f 0 = 0) →
      (∀ j < s, iteratedDeriv j f (Textbook.length m) = 0) → f = 0) ↔
      (r ≠ 1 ∧ s ≠ 1) := by
  rw [←real_iff,length_eq,trig_cmp (all_admissible m)]
  exact at_length he
end Referee

namespace Referee
open Real Set
set_option maxHeartbeats 1800000

-- At a first root of order a+3 the order-a value has an elementary sign.
theorem previous (a : ℕ) :
    sph (xi (a+1)) a = -sph (xi (a+1)) (a+2) := by
  have h := rec_sph (xi (a+1)) a
  rw [(first (a+1)).1.2,mul_zero] at h
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left (first (a+1)).1.1.ne')

theorem three_step (a : ℕ) :
    let x := xi (a+3)
    x^2*sph x a = (x^2-(2*(a:ℝ)+3)*(2*a+5))*sph x (a+4) := by
  let x := xi (a+3)
  have hz : sph x (a+3) = 0 := (first _).1.2
  have hn : sph x (a+2) = -sph x (a+4) := previous (a+2)
  have h0 := rec_sph x a
  have h1 := rec_sph x (a+1)
  rw [hn] at h0
  rw [hz,hn,Nat.cast_add,Nat.cast_one] at h1
  change x^2*sph x a = (x^2-(2*(a:ℝ)+3)*(2*a+5))*sph x (a+4)
  linear_combination x*h0 + (2*(a:ℝ)+3)*h1

theorem sign_before (a : ℕ) :
    sph (xi (a+1)) a < 0 := by
  rw [previous]
  exact neg_neg_of_pos (before _ (first _).1.1 (xi_mono (by omega)))

theorem order_six :
    root 3 1 < xi 6 ∧ (hi 6:ℝ)/10000 < root 3 2 := by
  have hu := three_step 3
  have h6 := bracket10000 6 (by decide) (by decide)
  have h3 := bracket10000 3 (by decide) (by decide)
  rw [show lo 6 = 105126 by decide +kernel,show hi 6 = 105130 by decide +kernel] at h6
  rw [show lo 3 = 69877 by decide +kernel] at h3
  norm_num at h6 h3 hu
  have hpos : 0 < sph (xi 6) 3 := by
    have h7 := before 7 (first 6).1.1 (xi_mono (by decide))
    have h9 : 0 < xi 6 ^ 2 - 99 := by nlinarith [show (10:ℝ)<xi 6 by linarith]
    exact pos_of_mul_pos_right (by rw [hu];exact mul_pos h9 h7) (sq_nonneg (xi 6))
  have hc : Continuous (U 3) := continuous_iff_continuousAt.mpr fun x => (U_d 3 x).continuousAt
  have hl : U 3 (xi 4) < 0 := mul_neg_of_pos_of_neg (first 4).1.1 (sign_before 3)
  have hr : 0 < U 3 (xi 6) := mul_pos (first 6).1.1 hpos
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc (xi_mono (by decide : 4<6)).le hc.continuousOn
    (show (0:ℝ) ∈ Icc (U 3 (xi 4)) (U 3 (xi 6)) from ⟨hl.le,hr.le⟩)
  have hp := (first 4).1.1.trans_le hs.1
  have hz := (mul_eq_zero.mp (show s*sph s 3 = 0 from he)).resolve_left hp.ne'
  have hh : s < xi 6 := lt_of_le_of_ne hs.2 (fun h => hr.ne' (h ▸ he))
  refine ⟨lt_of_le_of_lt ((succRoot 3 0).2 ⟨(xi_mono (by decide : 3<4)).trans_le hs.1,hp,hz⟩) hh,?_⟩
  have hj := pi_gap 3 0 2 (by decide)
  norm_num at hj
  rw [show hi 6 = 105130 by decide +kernel]
  change 2*π ≤ root 3 2 - xi 3 at hj
  norm_num;linarith [pi_gt_three]

-- X is the scaled regular-point ceiling of §9.4. Its p=0 test at m=6
-- is conservative, because the only possible index there is 1.
theorem actual_block_six {x : ℝ} {p : ℕ}
    (hx : xi 6 ≤ x) (hu : x ≤ (hi 6:ℝ)/10000)
    (hl : root 3 p < x) (hr : x < root 3 (p+1)) : p = 1 := by
  obtain ⟨h1,h2⟩ := order_six
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · have hp : p=0 := by omega
    subst p
    exact (not_lt.mpr hx) (hr.trans h1)
  exact (not_lt.mpr hu) (h2.trans_le (((root_mono 3).monotone h).trans hl.le))

def score (a b p : ℕ) :=
  let X := hi (a+b)
  let Y := lo (a+b)
  let c := CMP9.w a X p (Audit.l b)
  massCap X Y (lo a) c * (addUp (fun i => (column a b X Y p i).cap) (p+1))^2

theorem six_scores :
    score 3 3 0 = 990280466770057042817432 ∧ score 3 3 1 = 637945453419096079095688 ∧
    score 7 7 2 = 989027444217645939639200 := by decide +kernel

end Referee

namespace Referee
open Real Set
set_option maxHeartbeats 2400000

-- A uniform consequence of the comparison of first roots.
theorem ratio_seven (n : ℕ) (hn : 7 ≤ n) : xi n < 7/10*D n := by
  have h7 : xi 7 < 7/10 * D 7 := by
    have hu := (bracket10000 7 (by decide) (by decide)).2
    rw [show hi 7=116572 by decide +kernel] at hu
    norm_num [D] at hu ⊢
    linarith
  rcases hn.eq_or_lt with rfl|hlt
  · exact h7
  have hr := ratio hlt
  rw [div_lt_div_iff₀ (dp n) (first n).1.1] at hr
  apply lt_of_mul_lt_mul_left _ (dp 7).le
  nlinarith only [hr,mul_lt_mul_of_pos_right h7 (dp n)]

theorem order_three_gap (a : ℕ) (ha : 4 ≤ a) :
    xi a < xi (a+3) ∧ xi (a+3) < root a 1 := by
  let x := xi (a+3)
  have hx : 0 < x := (first _).1.1
  have h7 : x < 7/10*D (a+3) := ratio_seven _ (by omega)
  have hc : 0 < sph x (a+4) := before _ hx (xi_mono (by omega))
  have h0 : x^2 < (2*(a:ℝ)+3)*(2*a+5) := by
    have hj : (4:ℝ) ≤ a := by exact_mod_cast ha
    have h2 := pow_lt_pow_left₀ h7 hx.le (show 2 ≠ 0 by decide)
    rw [D] at h2
    push_cast at h2
    nlinarith [sq_nonneg ((a:ℝ)-4)]
  have hn : sph x a < 0 := by
    apply neg_of_mul_neg_right _ (sq_nonneg x)
    rw [show x^2*sph x a = _ from three_step a]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr h0) hc
  have short : x < root (a+1) 1 := by
    have h := ratio (show a+1 < a+3 by omega)
    rw [div_lt_div_iff₀ (dp _) hx] at h
    have he : D (a+1) = D (a+3)-4 := by unfold D;push_cast;ring
    rw [he] at h
    have hu : x - xi (a+1) < 28/10 := by
      apply lt_of_mul_lt_mul_right _ (dp (a+3)).le
      change (D (a+3)-4)*x < _ at h
      nlinarith
    have hgap := pi_gap (a+1) 0 1 (by decide)
    norm_num at hgap
    change π ≤ root (a+1) 1 - xi (a+1) at hgap
    linarith [pi_gt_three]
  refine ⟨xi_mono (by omega),?_⟩
  change x < root a 1
  by_contra! h
  have hne : root a 1 ≠ x := by
    intro he
    exact hn.ne (he ▸ root_zero a 1)
  have hlt := h.lt_of_ne hne
  have cont (n : ℕ) : Continuous (F n) :=
    continuous_iff_continuousAt.mpr fun t => (F_d n t).continuousAt
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (F a) (fun t => -t*F (a+1) t)
    hlt (cont a).continuousOn (fun t _ => F_d a t)
  have hf0 : F a (root a 1) = 0 :=
    (mul_eq_zero.mp (show root a 1 ^ a*F a (root a 1) = 0 from root_zero _ _)).resolve_left
      (pow_ne_zero _ (root_pos _ _).ne')
  have hfx : F a x < 0 := neg_of_mul_neg_right
    (show x^a*F a x < 0 from hn) (pow_pos hx _).le
  rw [hf0,sub_zero] at he
  have hsp := (root_pos a 1).trans hs.1
  have hfp : 0 < F (a+1) s := by
    have hh : -s*F (a+1) s < 0 := he.trans_lt (div_neg_of_neg_of_pos hfx (sub_pos.mpr hlt))
    by_contra! hh'
    exact (not_le.mpr hh) (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hsp.le) hh')
  have hnext : F (a+1) x < 0 := by
    have hr := rec_sph x (a+1)
    have hz : sph x (a+3)=0 := (first _).1.2
    have hp : sph x (a+2) = -sph x (a+4) := previous (a+2)
    rw [hz,add_zero,hp] at hr
    have h1 : sph x (a+1) < 0 := neg_of_mul_neg_right
      (hr.trans_lt (mul_neg_of_pos_of_neg (by positivity) (neg_lt_zero.mpr hc))) hx.le
    exact neg_of_mul_neg_right (show x^(a+1)*F (a+1) x < 0 from h1) (pow_pos hx _).le
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' hs.2.le (cont (a+1)).continuousOn
    (show (0:ℝ) ∈ Icc (F (a+1) x) (F (a+1) s) from ⟨hnext.le,hfp.le⟩)
  have ht0 : sph t (a+1) = 0 := by
    change t^(a+1)*F (a+1) t=0
    rw [hz,mul_zero]
  exact (not_le.mpr (ht.2.trans_lt short)) ((succRoot (a+1) 0).2
    ⟨((bracket a).2.trans hs.1).trans_le ht.1,hsp.trans_le ht.1,ht0⟩)
end Referee

namespace Referee
open Real Set
set_option maxHeartbeats 3200000

theorem eleven_sign : 0 < sph (xi 11) 7 := by
  let x := xi 11
  have h0 : sph x 11=0 := (first _).1.2
  have h1 : sph x 10= -sph x 12 := previous 10
  have h7 := rec_sph x 7
  have h8 := rec_sph x 8
  have h9 := rec_sph x 9
  norm_num at h7 h8 h9
  rw [h1] at h8
  rw [h0,h1] at h9
  have h : x^3*sph x 7 = (38*x^2-6783)*sph x 12 := by
    linear_combination x^2*h7 + 17*x*h8 + (323-x^2)*h9
  have hx : 16<x := by
    have hu := (bracket10000 11 (by decide) (by decide)).1
    rw [show lo 11=161445 by decide +kernel] at hu
    norm_num at hu;unfold x;linarith
  have ht : 0 < 38*x^2-6783 := by nlinarith
  exact pos_of_mul_pos_right (h.symm ▸ mul_pos ht (before 12 (first 11).1.1 (xi_mono (by decide))) :
    0 < x^3*sph x 7) (pow_pos (first 11).1.1 3).le

theorem fourteen_sign : sph (xi 14) 7 < 0 := by
  let x := xi 14
  have h0 : sph x 14=0 := (first _).1.2
  have h1 : sph x 13= -sph x 15 := previous 13
  have h7 := rec_sph x 7
  have h8 := rec_sph x 8
  have h9 := rec_sph x 9
  have h10 := rec_sph x 10
  have h11 := rec_sph x 11
  have h12 := rec_sph x 12
  norm_num at h7 h8 h9 h10 h11 h12
  rw [h1] at h11
  rw [h0,h1] at h12
  have h : x^6*sph x 7 = (x^6-2898*x^4+1147125*x^2-105306075)*sph x 15 := by
    linear_combination x^5*h7 + 17*x^4*h8 + (-x^5+323*x^3)*h9 +
      (-38*x^4+6783*x^2)*h10 + (x^5-1197*x^3+156009*x)*h11 +
      (63*x^4-36708*x^2+3900225)*h12
  have hx : 194/10 < x ∧ x < 1946/100 := by
    have hu := bracket10000 14 (by decide) (by decide)
    rw [show lo 14=194475 by decide +kernel,show hi 14=194479 by decide +kernel] at hu
    norm_num at hu;unfold x;constructor <;> linarith
  have hl : 376 < x^2 := by nlinarith [hx.1]
  have hh : x^2 < 379 := by nlinarith [hx.1,hx.2]
  have h4 : 376^2 < x^4 := by
    rw [show x^4=(x^2)^2 by ring]
    exact pow_lt_pow_left₀ hl (by norm_num) (by decide)
  have h6 : x^6 < 379^3 := by
    rw [show x^6=(x^2)^3 by ring]
    exact pow_lt_pow_left₀ hh (sq_nonneg _) (by decide)
  have ht : x^6-2898*x^4+1147125*x^2-105306075 < 0 := by linarith
  exact neg_of_mul_neg_right (h.trans_lt
    (mul_neg_of_neg_of_pos ht (before 15 (first 14).1.1 (xi_mono (by decide)))))
    (pow_pos (first 14).1.1 6).le

theorem cross {a i : ℕ} {u v : ℝ}
    (hu : root a i ≤ u) (huv : u < v) (hs : sph u a * sph v a < 0) :
    root a (i+1) < v := by
  have hp := (root_pos a i).trans_le hu
  have hc : Continuous (fun t => sph t a) :=
    (continuous_id'.pow _).mul (continuous_iff_continuousAt.mpr fun t => (F_d a t).continuousAt)
  have h : ∃ t ∈ Icc u v, sph t a = 0 := by
    rcases mul_neg_iff.mp hs with h|h
    · exact intermediate_value_Icc' huv.le hc.continuousOn
        (show (0:ℝ) ∈ Icc (sph v a) (sph u a) from ⟨h.2.le,h.1.le⟩)
    exact intermediate_value_Icc huv.le hc.continuousOn
      (show (0:ℝ) ∈ Icc (sph u a) (sph v a) from ⟨h.1.le,h.2.le⟩)
  obtain ⟨t,ht,hz⟩ := h
  have hl : u<t := ht.1.lt_of_ne (fun e => by rw [e,hz,zero_mul] at hs;exact lt_irrefl _ hs)
  have hh : t<v := ht.2.lt_of_ne (fun e => by rw [←e,hz,mul_zero] at hs;exact lt_irrefl _ hs)
  exact ((succRoot a i).2 ⟨hu.trans_lt hl,hp.trans hl,hz⟩).trans_lt hh

theorem order_fourteen :
    root 7 2 < xi 14 ∧ (hi 14:ℝ)/10000 < root 7 3 := by
  have h := cross (i:=0) (a:=7) (xi_mono (by decide : 7<8)).le
    (xi_mono (by decide : 8<11)) (mul_neg_of_neg_of_pos (sign_before 7) eleven_sign)
  refine ⟨cross h.le (xi_mono (by decide : 11<14)) (mul_neg_of_pos_of_neg eleven_sign fourteen_sign),?_⟩
  have h7 := (bracket10000 7 (by decide) (by decide)).1
  rw [show lo 7=116568 by decide +kernel] at h7
  have hg := pi_gap 7 0 3 (by decide)
  norm_num at h7 hg
  change 3*π ≤ root 7 3-xi 7 at hg
  rw [show hi 14=194479 by decide +kernel]
  norm_num;linarith [pi_gt_three]
end Referee
