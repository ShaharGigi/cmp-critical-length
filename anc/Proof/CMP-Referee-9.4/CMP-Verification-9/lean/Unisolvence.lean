import Intervals
open CMP7 CMP8 Finset Module Complex Polynomial
noncomputable section
namespace CMP9
set_option maxHeartbeats 1100000
variable {m : ℕ} {f : RF} {S : Set ℝ} {s : Finset ℝ} {w : ℝ → ℕ}

theorem node_count (hs : ∀ x ∈ s, x ∈ S) (hp : ∀ x ∈ s, 0 < w x)
    (hz : ∀ x ∈ s, jets (w x) x f) : Zeros f S (∑ x ∈ s, w x) := by
  induction s using Finset.strongInductionOn generalizing S with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · let x := s.min' hn
      have hx : x ∈ s := s.min'_mem hn
      have hh (y : ℝ) (hy : y ∈ s.erase x) : y ∈ S ∩ Set.Ioi x := by
        obtain ⟨hne,h⟩ := mem_erase.mp hy
        exact ⟨hs _ h,lt_of_le_of_ne (s.min'_le _ h) (Ne.symm hne)⟩
      have ht := ih (s.erase x) (erase_ssubset hx) hh
        (fun y h => hp y (mem_erase.mp h).2) (fun y h => hz y (mem_erase.mp h).2)
      rw [←add_sum_erase s w hx]
      have h := hz x hx
      have h1 : w x=w x-1+1 := by have := hp x hx;omega
      rw [h1] at h ⊢
      exact .cons (hs _ hx) h ht
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    exact .nil _

abbrev Index (s : Finset ℝ) (w : ℝ → ℕ) := Σ x : s, Fin (w x.val)
def dataMap (n : ℕ) (s : Finset ℝ) (w : ℝ → ℕ) : Pair n →ₗ[ℂ] (Index s w → ℂ) :=
  LinearMap.pi fun j => (LinearMap.proj j.2).comp (jetMap n (w j.1.val) j.1.val)

theorem injective (h : EC m S) (hs : ∀ x ∈ s, x ∈ S) (hp : ∀ x ∈ s, 0 < w x)
    (hn : ∑ x ∈ s, w x=2*m+2) : Function.Injective (dataMap (m+1) s w) := by
  rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro a ha
  have hf : Member (m+1) (fn a) := ⟨_,_,val_low a.1,val_low a.2,rfl⟩
  have he (c : ℂ) : reCLM ∘ (c • fn a) = 0 := by
    have hc := member_scale c hf
    apply h _ (to_trig (member_re hc))
    rw [←hn]
    apply node_count hs hp
    intro x hx i hi
    have hz : iteratedDeriv i (fn a) x=0 := congrFun ha ⟨⟨x,hx⟩,⟨i,hi⟩⟩
    change iteratedDeriv i (reCLM ∘ (c • fn a)) x=0
    rw [real_derivs reCLM (member_smooth hc),d_scale (member_smooth hf),hz,mul_zero,map_zero]
  have hu : fn a=0 := by
    funext t
    change fn a t=0
    by_cases ht : fn a t=0
    · exact ht
    exfalso
    have h1 : ((fn a t)⁻¹*fn a t).re=0 := congrFun (he (fn a t)⁻¹) t
    rw [inv_mul_cancel₀ ht,one_re] at h1
    exact one_ne_zero h1
  obtain ⟨h1,h2⟩ := wave_unique _ _ hu
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

def Hermite (m : ℕ) (S : Set ℝ) := ∀ (s : Finset ℝ) (w : ℝ → ℕ),
    (∀ x ∈ s, x ∈ S) → (∀ x ∈ s, 0 < w x) → (∑ x ∈ s, w x)=2*m+2 →
    ∀ y : Index s w → ℝ, ∃! f : RF, Trig m f ∧
      ∀ j : Index s w, iteratedDeriv j.2.val f j.1.val = y j

theorem solve (h : EC m S) : Hermite m S := by
  intro s w hs hp hn y
  have hi := injective h hs hp hn
  let e := degreeLTEquiv ℂ (m+1)
  letI : FiniteDimensional ℂ (Poly (m+1)) := e.symm.finiteDimensional
  have hd : finrank ℂ (Pair (m+1))=finrank ℂ (Index s w → ℂ) := by
    rw [finrank_prod,e.finrank_eq,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_sigma]
    simp only [Fintype.card_fin,sum_coe_sort,hn];omega
  obtain ⟨a,ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
    (fun j => (y j:ℂ))
  have hf : Member (m+1) (fn a) := ⟨_,_,val_low a.1,val_low a.2,rfl⟩
  refine ⟨reCLM ∘ fn a,⟨to_trig (member_re hf),?_⟩,?_⟩
  · intro j
    have hh : iteratedDeriv j.2.val (fn a) j.1.val = (y j:ℂ) := congrFun ha j
    rw [real_derivs _ (member_smooth hf),hh];rfl
  rintro g ⟨hg,hg'⟩
  have hk := r_smooth (of_trig hg)
  obtain ⟨p,q,hp',hq',he⟩ := of_trig hg
  let u : Pair (m+1) := (⟨p,mem_degreeLT.mpr hp'⟩,⟨q,mem_degreeLT.mpr hq'⟩)
  have h1 : fn u=ofRealCLM ∘ g := he
  have hu : u=a := by
    apply hi
    rw [ha]
    funext j
    change iteratedDeriv j.2.val (fn u) j.1.val=(y j:ℂ)
    rw [h1,r_cast hk,hg']
  rw [←hu,h1];rfl
end CMP9
namespace CMP9
variable {m : ℕ} {S : Set ℝ} {a : ℝ}
theorem hermite_obstruction (h : Hermite m S) (ha : a ∈ S) (hb : a+xi m ∈ S) : False := by
  classical
  let s : Finset ℝ := {a,a+xi m}
  let w : ℝ → ℕ := fun t => if t=a then 2*m+1 else 1
  have he : a ≠ a+xi m := by linarith [(first m).1.1]
  have hs (t : ℝ) (ht : t ∈ s) : t ∈ S := by
    simp only [s,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl <;> assumption
  have hp (t : ℝ) (_ : t ∈ s) : 0<w t := by unfold w;split <;> omega
  have hn : ∑ x ∈ s, w x=2*m+2 := by
    rw [show s=insert a {a+xi m} from rfl,sum_insert (by simpa using he),sum_singleton]
    simp [w,he.symm]
  obtain ⟨f,hf,hne,hz,hv⟩ := real_witness m
  let g := fun t => f (t + -a)
  have hg : Trig m g := to_trig (member_shift hf (-a))
  have hk : g≠0 := by
    intro H
    apply hne
    funext t
    simpa [g] using congrFun H (t+a)
  have hj (j : Index s w) : iteratedDeriv j.2.val g j.1.val = 0 := by
    unfold g
    rw [iteratedDeriv_comp_add_const]
    obtain ⟨⟨t,ht⟩,i⟩ := j
    change iteratedDeriv i.val f (t + -a)=0
    have hi : i.val < w t := i.isLt
    simp only [s,mem_insert,mem_singleton] at ht
    rcases ht with ht|ht
    · rw [show t + -a = 0 by rw [ht,add_neg_cancel]]
      have heq : w t=2*m+1 := if_pos ht
      exact hz _ (hi.trans_le heq.le)
    have h0 : i.val < 1 := by simpa [w,ht,he.symm] using hi
    rw [show i.val=0 by omega,iteratedDeriv_zero,ht,show a+xi m + -a=xi m by ring,hv]
  have hzero : Trig m 0 := by
    exact to_trig (show RealMem (m+1) 0 by simpa using r_scale (of_trig hg) (0:ℝ))
  have hder (j : ℕ) : iteratedDeriv j (0:RF)=0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun t => (hasDerivAt_const t (0:ℝ)).deriv
  exact hk ((h s w hs hp hn 0).unique ⟨hg,hj⟩ ⟨hzero,fun j => by rw [hder];rfl⟩)

theorem hermite_criterion (m : ℕ) (h : Set.OrdConnected S) :
    Hermite m S ↔ ¬∃ a : ℝ, Set.Icc a (a+lengthCMP m) ⊆ S := by
  refine ⟨?_,fun he => solve ((interval_criterion m h).mpr he)⟩
  rw [trig_cmp (all_admissible m)]
  rintro hh ⟨a,ha⟩
  have hp : a ≤ a+xi m := le_add_of_nonneg_right (first m).1.1.le
  exact hermite_obstruction hh (ha (Set.left_mem_Icc.mpr hp)) (ha (Set.right_mem_Icc.mpr hp))

theorem cmp (m : ℕ) : IsLeast {t : ℝ | 0<t ∧ besselJ m t=0} (lengthCMP m) ∧
    ∀ S : Set ℝ, Set.OrdConnected S →
      (EC m S ↔ ¬∃ a : ℝ, Set.Icc a (a+lengthCMP m) ⊆ S) ∧
      (Hermite m S ↔ EC m S) := by
  refine ⟨(critical_length m).1,fun S h => ⟨interval_criterion m h,?_⟩⟩
  rw [hermite_criterion m h,interval_criterion m h]
end CMP9
