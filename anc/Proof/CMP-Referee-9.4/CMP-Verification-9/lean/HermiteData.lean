import AllSplits
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

open Module
abbrev RF := ℝ → ℝ
def RealMem (n : ℕ) (f : RF) := Member n (ofRealCLM ∘ f)
def jets (n : ℕ) (x : ℝ) (f : RF) := ∀ i < n, iteratedDeriv i f x = 0
variable {y : ℝ} {n r s : ℕ} {f g : RF}

theorem r_smooth (h : RealMem n f) : ContDiff ℝ ∞ f :=
  reCLM.contDiff.comp (member_smooth h)
theorem r_cast (h : ContDiff ℝ ∞ f) (x : ℝ) (i : ℕ) :
    iteratedDeriv i (ofRealCLM ∘ f) x = Complex.ofReal (iteratedDeriv i f x) :=
  real_derivs ofRealCLM h _ _
theorem r_scale (h : RealMem n f) (c : ℝ) : RealMem n (c • f) := by
  have hh := member_scale (c:ℂ) h
  unfold RealMem
  convert hh using 1
  funext x;exact ofReal_mul c (f x)
theorem r_add (h : RealMem n f) (k : RealMem n g) : RealMem n (f+g) := by
  have hh := member_add h k
  unfold RealMem
  convert hh using 1
  funext x;exact ofReal_add (f x) (g x)

theorem jets_cast (h : RealMem n f) (hv : jets s y f) : vanish s y (ofRealCLM ∘ f) :=
  fun i hi => by rw [r_cast (r_smooth h),hv i hi,ofReal_zero]

theorem r_unique (h : Free n r s y) (hf : RealMem n f) (ha : jets r 0 f) (hb : jets s y f) :
    f=0 := by
  have H : both r s y (ofRealCLM ∘ f) := ⟨jets_cast hf ha,jets_cast hf hb⟩
  obtain ⟨p,q,hp,hq,he⟩ := hf
  rw [←he] at H
  obtain ⟨rfl,rfl⟩ := h _ _ hp hq H
  rw [zero_wave] at he
  exact funext fun t => ofReal_injective ((congrFun he t).symm.trans ofReal_zero.symm)

abbrev Pair (n : ℕ) := Poly n × Poly n
def fn (a : Pair n) : Fn := wave a.1.val a.2.val
def jetMap (n r : ℕ) (t : ℝ) : Pair n →ₗ[ℂ] (Fin r → ℂ) where
  toFun a i := iteratedDeriv i (fn a) t
  map_add' a b := by
    funext i
    have h : fn (a+b)=fn a+fn b := add_wave _ _ _ _
    rw [h]
    exact iteratedDeriv_add ((wave_smooth _ _).of_le (ltInf i).le).contDiffAt
      ((wave_smooth _ _).of_le (ltInf i).le).contDiffAt
  map_smul' c a := by
    funext i
    have h : fn (c • a)=c • fn a := by
      change wave (c • a.1.val) (c • a.2.val) = _
      rw [smul_eq_C_mul,smul_eq_C_mul];exact scale_wave _ _ _
    rw [h]
    exact d_scale (wave_smooth _ _) _ _ _

theorem interpolate (h : Free n r s y) (he : r+s=2*n) :
    Function.Surjective ((jetMap n r 0).prod (jetMap n s y)) := by
  let e := degreeLTEquiv ℂ n
  letI : FiniteDimensional ℂ (Poly n) := e.symm.finiteDimensional
  have hd : finrank ℂ (Pair n) = finrank ℂ ((Fin r → ℂ) × (Fin s → ℂ)) := by
    rw [finrank_prod,finrank_prod,e.finrank_eq]
    simp only [finrank_pi,Fintype.card_fin];omega
  rw [←LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd,
    ←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro a ha
  have h₁ : jetMap n r 0 a=0 := congrArg Prod.fst ha
  have h₂ : jetMap n s y a=0 := congrArg Prod.snd ha
  obtain ⟨hp,hq⟩ := h _ _ (val_low a.1) (val_low a.2)
    ⟨fun i hi => congrFun h₁ ⟨i,hi⟩,fun i hi => congrFun h₂ ⟨i,hi⟩⟩
  exact Prod.ext (Subtype.ext hp) (Subtype.ext hq)

theorem pivot_data (h : Free n r (s+1) y) (he : r+(s+1)=2*n) :
    ∃ f, RealMem n f ∧ jets r 0 f ∧ jets s y f ∧ f≠0 := by
  obtain ⟨a,ha⟩ := interpolate h he (0,fun i => if i.val=s then 1 else 0)
  have h₁ : jetMap n r 0 a=0 := congrArg Prod.fst ha
  have h₂ : jetMap n (s+1) y a=fun i => if i.val=s then 1 else 0 := congrArg Prod.snd ha
  have hm : Member n (fn a) := ⟨_,_,val_low a.1,val_low a.2,rfl⟩
  let f := reCLM ∘ fn a
  have hj (j : ℕ) (t : ℝ) : iteratedDeriv j f t = (iteratedDeriv j (fn a) t).re :=
    real_derivs reCLM (member_smooth hm) _ _
  refine ⟨f,member_re hm,?_,?_,?_⟩
  · intro i hi
    have hv : iteratedDeriv i (fn a) 0=0 := congrFun h₁ ⟨i,hi⟩
    rw [hj,hv,zero_re]
  · intro i hi
    have hv : iteratedDeriv i (fn a) y=0 := (congrFun h₂ ⟨i,by omega⟩).trans (if_neg hi.ne)
    rw [hj,hv,zero_re]
  intro hz
  have hv : iteratedDeriv s (fn a) y=1 := (congrFun h₂ ⟨s,by omega⟩).trans (if_pos rfl)
  have hh := hj s y
  rw [hz,hv,one_re] at hh
  have h0 (j : ℕ) : iteratedDeriv j (0:RF)=0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun t => (hasDerivAt_const t (0:ℝ)).deriv
  rw [h0] at hh
  exact zero_ne_one hh
end CMP8
