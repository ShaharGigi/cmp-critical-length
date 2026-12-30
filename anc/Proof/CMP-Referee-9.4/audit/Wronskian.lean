import Endpoints

/-!
The trailing Wronskians of Carnicer, Mainar and Peña, Proposition 3 and §4.
At the origin only exact orders of vanishing are required, with either sign
on each leading derivative. We number columns from zero.
-/
open CMP6 CMP7 CMP8 CMP9 Matrix
noncomputable section
namespace Referee
set_option maxHeartbeats 1800000
variable {m r s : ℕ} {x : ℝ} {u : Fin s → RF}

def Canonical (m r : ℕ) (u : Fin s → RF) : Prop :=
  ∀ i, Textbook.space m (u i) ∧
    (∀ j < r+i.val, iteratedDeriv j (u i) 0 = 0) ∧
    iteratedDeriv (r+i.val) (u i) 0 ≠ 0

def jetBlock (u : Fin s → RF) (r : ℕ) (x : ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  fun i j => iteratedDeriv (r+i.val) (u j) x

def wronskian (u : Fin s → RF) (x : ℝ) : ℝ := (jetBlock u 0 x).det

theorem canonical_exists (he : r+s = 2*m+2) : ∃ u : Fin s → RF, Canonical m r u := by
  have hl : 0 < Textbook.length m := (critical_length_thm m).2.1.1.1
  obtain ⟨hb,hi⟩ := (critical_length_thm m).2.2 ({0} : Set ℝ) (by infer_instance)
  have ht : Textbook.interpolation m {0} := by
    rw [hi,hb]
    rintro ⟨a,ha⟩
    have h1 : a = 0 := ha (Set.left_mem_Icc.mpr (by linarith))
    have h2 : a+Textbook.length m = 0 := ha (Set.right_mem_Icc.mpr (by linarith))
    linarith
  have hex (i : Fin s) : ∃ f : RF, Textbook.space m f ∧
      (∀ j < r+i.val, iteratedDeriv j f 0 = 0) ∧ iteratedDeriv (r+i.val) f 0 ≠ 0 := by
    obtain ⟨f,⟨hf,hj⟩,_⟩ := ht {0} (fun _ => 2*m+2)
      (by simp) (by simp) (by simp) (fun k => if k.2.val = r+i.val then 1 else 0)
    have hv (j : ℕ) (hl : j < 2*m+2) :
        iteratedDeriv j f 0 = if j = r+i.val then 1 else 0 :=
      hj ⟨⟨0,by simp⟩,⟨j,hl⟩⟩
    exact ⟨f,hf,fun j h => (hv j (by omega)).trans (if_neg h.ne),
      by rw [hv _ (by omega),if_pos rfl];exact one_ne_zero⟩
  choose u hu using hex
  exact ⟨u,hu⟩

theorem left_unit (h : Canonical m r u) : IsUnit (jetBlock u r 0) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Matrix.det_of_lowerTriangular]
  · exact Finset.prod_ne_zero_iff.mpr (fun j _ => (h j).2.2)
  intro i j hij
  have hh : i.val < j.val := hij
  exact (h j).2.1 _ (Nat.add_lt_add_left hh r)

def combineW (u : Fin s → RF) (c : Fin s → ℝ) : RF := ∑ i, c i • u i

theorem evalW (h : Canonical m r u) (c : Fin s → ℝ) :
    RealMem (m+1) (combineW u c) ∧ ∀ k x,
      iteratedDeriv k (combineW u c) x = ∑ i, iteratedDeriv k (u i) x * c i := by
  unfold combineW
  generalize (Finset.univ : Finset (Fin s)) = t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : Textbook.space m 0 := ⟨0,0,by simp,by simp,by simp⟩
    refine ⟨of_trig (space_iff.mp h0),fun k x => ?_⟩
    have hd : iteratedDeriv k (0:RF) = 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [iteratedDeriv_succ,ih]
        exact funext fun z => (hasDerivAt_const z (0:ℝ)).deriv
    rw [hd];rfl
  | @insert i t hi ih =>
    have ht := of_trig (space_iff.mp (h i).1)
    rw [Finset.sum_insert hi]
    refine ⟨r_add (r_scale ht _) ih.1,fun k x => ?_⟩
    rw [Finset.sum_insert hi,iteratedDeriv_add
      ((r_smooth (r_scale ht (c i))).of_le (ltInf k).le).contDiffAt
      ((r_smooth ih.1).of_le (ltInf k).le).contDiffAt,
      iteratedDeriv_const_smul ((r_smooth ht).of_le (ltInf k).le).contDiffAt,
      smul_eq_mul,mul_comm,ih.2 k x]

theorem block_eval (h : Canonical m r u) (c : Fin s → ℝ) (k : ℕ) (x : ℝ) (i : Fin s) :
    (jetBlock u k x *ᵥ c) i = iteratedDeriv (k+i.val) (combineW u c) x :=
  ((evalW h c).2 _ _).symm

theorem left_low (h : Canonical m r u) (c : Fin s → ℝ) : jets r 0 (combineW u c) := by
  intro k hk
  rw [(evalW h c).2]
  exact Finset.sum_eq_zero fun i _ => by rw [(h i).2.1 _ (by omega),zero_mul]

theorem diff_mem {f g : RF} (h : RealMem (m+1) f) (k : RealMem (m+1) g) :
    RealMem (m+1) (f-g) := by
  simpa [sub_eq_add_neg] using r_add h (r_scale k (-1))

theorem wronskian_iff (he : r+s=2*m+2) (h : Canonical m r u) (hx : 0 < x) :
    wronskian u x ≠ 0 ↔ Free (m+1) r s x := by
  rw [wronskian,←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,
    ←Matrix.mulVec_injective_iff_isUnit,real_iff]
  constructor
  · intro hinj f hf ha hb
    have hm := of_trig (space_iff.mp hf)
    obtain ⟨c,hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (left_unit h)
      (fun i : Fin s => iteratedDeriv (r+i.val) f 0)
    have hg := (evalW h c).1
    have hall : jets (2*(m+1)) 0 (f-combineW u c) := by
      intro k hk
      rw [d_minus (r_smooth hm) (r_smooth hg)]
      by_cases hl : k<r
      · rw [ha _ hl,left_low h c _ hl,sub_self]
      have hh := (block_eval h c r 0 ⟨k-r,by omega⟩).symm.trans (congrFun hc _)
      change iteratedDeriv (r+(k-r)) _ _ = iteratedDeriv (r+(k-r)) _ _ at hh
      rw [show r+(k-r)=k by omega] at hh
      rw [hh,sub_self]
    have eq : f = combineW u c :=
      sub_eq_zero.mp (r_unique (even_free (m+1) 0 hx) (diff_mem hm hg) hall (by simp [jets]))
    have hz : c = 0 := by
      apply hinj
      rw [Matrix.mulVec_zero]
      funext i
      rw [block_eval h,zero_add,←eq]
      exact hb _ i.isLt
    rw [eq,hz];simp [combineW]
  intro hfree c d hcd
  have hc := (evalW h c).1
  have hd := (evalW h d).1
  have eq : combineW u c = combineW u d := by
    apply sub_eq_zero.mp
    apply hfree _ (space_iff.mpr (to_trig (diff_mem hc hd)))
    · intro k hk
      rw [d_minus (r_smooth hc) (r_smooth hd),left_low h c _ hk,left_low h d _ hk,sub_self]
    intro k hk
    have eq := (block_eval h c 0 x ⟨k,hk⟩).symm.trans
      ((congrFun hcd _).trans (block_eval h d 0 x _))
    simp only [zero_add] at eq
    rw [d_minus (r_smooth hc) (r_smooth hd),eq,sub_self]
  apply Matrix.mulVec_injective_iff_isUnit.mpr (left_unit h)
  funext i
  rw [block_eval h,block_eval h,eq]

theorem wronskian_at_or_before (he : r+s=2*m+2) (h : Canonical m r u)
    (hx : 0 < x) (hu : x ≤ Textbook.length m) :
    wronskian u x = 0 ↔ x = Textbook.length m ∧ (r=1 ∨ s=1) := by
  rw [length_eq,trig_cmp (all_admissible m)] at hu ⊢
  rcases hu.eq_or_lt with rfl|ht
  · have H := (wronskian_iff he h hx).trans (at_length he)
    tauto
  have hh := (wronskian_iff he h hx).mpr (all_cuts (all_admissible m) hx ht (by omega))
  simp [hh,ht.ne]

-- Proposition 3 uses only j > (2m+1)/2. In this half there is a unique
-- index where the first zero occurs, including the boundary case m=0.
theorem cmp_wronskians (he : r+s=2*m+2) (hj : m < r) (h : Canonical m r u)
    (hx : 0 < x) (hu : x ≤ Textbook.length m) :
    wronskian u x = 0 ↔ x = Textbook.length m ∧ r=2*m+1 := by
  rw [wronskian_at_or_before he h hx hu]
  exact and_congr_right fun _ => by omega

def trailing {m : ℕ} (v : Fin (2*m+2) → RF) (r : ℕ) :
    Fin (2*m+2-r) → RF :=
  fun i => v ⟨r+i.val,by omega⟩

theorem trailing_canonical {v : Fin (2*m+2) → RF} (hv : Canonical m 0 v) (r : ℕ) :
    Canonical m r (trailing v r) := by
  intro i
  simpa only [trailing,zero_add] using hv ⟨r+i.val,by omega⟩

theorem first_wronskian {v : Fin (2*m+2) → RF} (hv : Canonical m 0 v) :
    IsLeast {t : ℝ | 0 < t ∧ ∃ j : ℕ, m < j ∧ j ≤ 2*m+1 ∧
        wronskian (trailing v j) t = 0} (Textbook.length m) ∧
    ∀ j : ℕ, m < j → j ≤ 2*m+1 →
      (wronskian (trailing v j) (Textbook.length m) = 0 ↔ j = 2*m+1) := by
  have hl : 0 < Textbook.length m := (critical_length_thm m).2.1.1.1
  have hit (j : ℕ) (h1 : m<j) (h2 : j ≤ 2*m+1) :
      wronskian (trailing v j) (Textbook.length m) = 0 ↔ j = 2*m+1 := by
    rw [cmp_wronskians (by omega) h1 (trailing_canonical hv j) hl le_rfl]
    simp
  refine ⟨⟨⟨hl,2*m+1,by omega,le_rfl,(hit (2*m+1) (by omega) le_rfl).mpr rfl⟩,?_⟩,hit⟩
  rintro t ⟨ht,j,hj,hu,hz⟩
  by_contra! hlt
  exact hlt.ne ((cmp_wronskians (by omega) hj (trailing_canonical hv j) ht hlt.le).mp hz).1
end Referee
#print Referee.Canonical
#print Referee.jetBlock
#print Referee.wronskian
#check Referee.canonical_exists
#check Referee.wronskian_iff
#check Referee.wronskian_at_or_before
#check Referee.cmp_wronskians
#print axioms Referee.canonical_exists
#print axioms Referee.wronskian_iff
#print axioms Referee.wronskian_at_or_before
#print axioms Referee.cmp_wronskians
#print Referee.trailing
#check Referee.first_wronskian
#print axioms Referee.first_wronskian
