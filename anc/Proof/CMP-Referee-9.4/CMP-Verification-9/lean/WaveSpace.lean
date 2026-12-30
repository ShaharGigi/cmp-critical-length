import PureEndpoint
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

open scoped ComplexConjugate
variable {p q a b : ℂ[X]} {n m : ℕ} {f g : Fn}

def Member (n : ℕ) (f : Fn) := ∃ p q, low n p ∧ low n q ∧ wave p q = f
theorem member_smooth (h : Member n f) : ContDiff ℝ ∞ f := by
  obtain ⟨p,q,_,_,rfl⟩ := h;exact wave_smooth _ _

theorem wave_unique (p q : ℂ[X]) (h : wave p q=0) : p=0 ∧ q=0 := by
  refine separate (by norm_num : (-2:ℝ) ≠ 0) p q ?_
  intro t _
  have hh := congrFun h t
  simp only [wave,Pi.add_apply,term,Pi.zero_apply] at hh
  apply mul_left_cancel₀ (show kernel 1 t ≠ 0 from exp_ne_zero _)
  have hmul : kernel 1 t*kernel (-2) t=kernel (-1) t := by
    rw [kernel,kernel,kernel,←exp_add]
    push_cast;congr 1;ring
  rw [mul_add,←mul_assoc,hmul,mul_zero]
  exact hh

theorem add_wave (p q a b : ℂ[X]) : wave (p+a) (q+b)=wave p q+wave a b := by
  funext z;simp only [wave,term,Pev,Pi.add_apply,eval_add];ring
theorem scale_wave (p q : ℂ[X]) (c : ℂ) :
    wave (C c*p) (C c*q)=c • wave p q := by
  funext z;simp only [wave,term,Pev,Pi.add_apply,eval_mul,eval_C,Pi.smul_apply,smul_eq_mul];ring
theorem member_add (h : Member n f) (k : Member n g) : Member n (f+g) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  obtain ⟨a,b,ha,hb,rfl⟩ := k
  exact ⟨_,_,lt_of_le_of_lt (degree_add_le _ _) (max_lt hp ha),
    lt_of_le_of_lt (degree_add_le _ _) (max_lt hq hb),add_wave p q a b⟩
theorem member_scale (c : ℂ) (h : Member n f) : Member n (c • f) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  exact ⟨_,_,low_const hp _,low_const hq _,scale_wave _ _ _⟩

theorem low_comp (hp : low n p) (hq : q.natDegree=1) : low n (p.comp q) := by
  by_cases hz : p.comp q=0
  · rw [hz];exact low_zero _
  have hn : p ≠ 0 := by intro h;apply hz;rw [h,zero_comp]
  apply (natDegree_lt_iff_degree_lt hz).mp
  refine lt_of_le_of_lt natDegree_comp_le ?_
  rw [hq,mul_one]
  exact (natDegree_lt_iff_degree_lt hn).mpr hp

theorem member_shift (h : Member n f) (x : ℝ) : Member n (fun t => f (t+x)) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  refine ⟨_,_,low_const (low_comp hp (natDegree_X_add_C (x:ℂ))) (kernel 1 x),
    low_const (low_comp hq (natDegree_X_add_C (x:ℂ))) (kernel (-1) x),?_⟩
  funext z
  have he (a : ℝ) : kernel a (z+x)=kernel a z*kernel a x := by
    rw [kernel,kernel,kernel,ofReal_add,mul_add,exp_add]
  simp only [wave,term,Pi.add_apply,Pev,eval_mul,eval_C,eval_comp,eval_X,eval_add,ofReal_add,he]
  ring

theorem member_flip (h : Member n f) : Member n (fun t => f (-t)) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  have he : (-X:ℂ[X]).natDegree=1 := by rw [natDegree_neg,natDegree_X]
  refine ⟨_,_,low_comp hq he,low_comp hp he,?_⟩
  funext z
  simp only [wave,term,Pi.add_apply,Pev,eval_comp,eval_neg,eval_X,kernel,
    ofReal_neg,ofReal_one,mul_one,mul_neg,neg_mul,neg_neg]
  ring

theorem member_conj (h : Member n f) : Member n (fun t => conj (f t)) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  have hc (p : ℂ[X]) (t : ℝ) : Pev (p.map (starRingEnd ℂ)) t = conj (Pev p t) := by
    simp only [Pev,eval_map]
    simpa only [conj_ofReal] using (eval₂_at_apply (p:=p) (starRingEnd ℂ) (t:ℂ))
  refine ⟨q.map (starRingEnd ℂ),p.map (starRingEnd ℂ),
    lt_of_le_of_lt degree_map_le hq,lt_of_le_of_lt degree_map_le hp,?_⟩
  funext z
  simp only [wave,term,Pi.add_apply,hc,kernel,map_neg,map_add,map_mul,←Complex.exp_conj,
    conj_ofReal,conj_I,ofReal_neg,ofReal_one,mul_one,mul_neg,neg_mul,neg_neg]
  ring

theorem member_re (h : Member n f) : Member n (fun t => ((f t).re:ℂ)) := by
  have he := member_scale (2:ℂ)⁻¹ (member_add h (member_conj h))
  convert he using 1
  funext t
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_conj,ofReal_mul,ofReal_ofNat]
  ring

theorem real_derivs {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℝ → E}
    (A : E →L[ℝ] F) (hs : ContDiff ℝ ∞ h) (i : ℕ) (t : ℝ) :
    iteratedDeriv i (A ∘ h) t = A (iteratedDeriv i h t) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    rw [iteratedDeriv_succ,funext ih,iteratedDeriv_succ]
    exact (A.hasFDerivAt.comp_hasDerivAt t
      ((hs.differentiable_iteratedDeriv i (ltInf i)) t).hasDerivAt).deriv
end CMP8
