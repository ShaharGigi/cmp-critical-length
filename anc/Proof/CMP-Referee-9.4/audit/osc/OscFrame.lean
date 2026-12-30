import OscWave
open Complex Polynomial CMP6.Fourier CMP7 CMP8
open scoped ContDiff
noncomputable section
namespace Osc
set_option maxHeartbeats 1250000


open Matrix
variable {m r s n : ℕ} {x : ℝ} {f : Fn}

abbrev Sq (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

def block (u : Fin r → Fn) (k : ℕ) (x : ℝ) : Sq r :=
  fun i j => iteratedDeriv (k+i.val) (u j) x

def frame (m r : ℕ) (j : Fin r) := iteratedDeriv j.val (phi m)

def tau (m r : ℕ) (x : ℝ) : ℂ :=
  (of fun i j : Fin r => iteratedDeriv (i.val+j.val) (phi m) x).det

theorem tau_eq (m r : ℕ) (x : ℝ) : tau m r x = (block (frame m r) 0 x).det := by
  unfold tau; congr 1; ext i j; simp [block,frame,stack]

theorem frameL (he : s+r=2*m+2) (j : Fin r) :
    vanish s 0 (frame m r j) := by
  intro k hk
  rw [frame,stack]
  exact phi_low m _ (by omega)

theorem frameH (he : s+r=2*m+2) :
    IsUnit (block (frame m r) s 0) := by
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  intro hz
  let A := block (frame m r) s 0
  have ht : (A.submatrix id Fin.revPerm).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have h : i.val < j.val := hij
    simp only [A,submatrix_apply,id_eq,block,frame,stack,Fin.revPerm_apply,Fin.val_rev]
    exact phi_low m _ (by omega)
  have hd := det_permute' Fin.revPerm A
  rw [det_of_lowerTriangular _ ht,show A.det=0 from hz,mul_zero] at hd
  apply (Finset.prod_ne_zero_iff.mpr _ ) hd
  intro i _
  simp only [A,submatrix_apply,id_eq,block,frame,stack,Fin.revPerm_apply,Fin.val_rev]
  rw [show s+i.val+(r-(i.val+1)) = 2*m+1 by omega]
  exact phi_high _

def mix (u : Fin r → Fn) (c : Fin r → ℂ) : Fn := ∑ j, c j • u j

theorem mixEval {u : Fin r → Fn} (h : ∀ j, Member n (u j)) (c : Fin r → ℂ) :
    Member n (mix u c) ∧ ∀ k x, iteratedDeriv k (mix u c) x =
      ∑ j, iteratedDeriv k (u j) x * c j := by
  unfold mix
  generalize (Finset.univ : Finset (Fin r)) = t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨0,0,low_zero _,low_zero _,zero_wave⟩,fun k x => vanish_zero (k+1) x k (by omega)⟩
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj]
    have hm := member_scale (c j) (h j)
    refine ⟨member_add hm ih.1, fun k x => ?_⟩
    rw [Finset.sum_insert hj,iteratedDeriv_add
      ((member_smooth hm).of_le (ltInf k).le).contDiffAt
      ((member_smooth ih.1).of_le (ltInf k).le).contDiffAt,
      d_scale (member_smooth (h j)),mul_comm,ih.2 k x]

def frameMix (m r : ℕ) (c : Fin r → ℂ) :=
  mixEval (u:=frame m r) (fun j => iterD (phi_mem m) j.val : ∀ j, Member (m+1) (frame m r j)) c

theorem frameMul (m r : ℕ) (c : Fin r → ℂ) (k : ℕ) (x : ℝ) (i : Fin r) :
    (block (frame m r) k x *ᵥ c) i =
      iteratedDeriv (k+i.val) (mix (frame m r) c) x :=
  ((frameMix m r c).2 _ _).symm

theorem mixL (he : s+r=2*m+2) (c : Fin r → ℂ) :
    vanish s 0 (mix (frame m r) c) := by
  intro j hj
  rw [(frameMix m r c).2]
  exact Finset.sum_eq_zero fun i _ => by rw [frameL he i _ hj,zero_mul]

theorem expand (he : s+r=2*m+2) (hf : Member (m+1) f) (hl : vanish s 0 f) :
    ∃ c : Fin r → ℂ, mix (frame m r) c = f := by
  obtain ⟨c,hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (frameH he)
    (fun i : Fin r => iteratedDeriv (s+i.val) f 0)
  have hg := (frameMix m r c).1
  refine ⟨c,sub_eq_zero.mp ?_⟩
  have hsub : Member (m+1) (mix (frame m r) c - f) := by
    simpa [sub_eq_add_neg] using member_add hg (member_scale (-1) hf)
  apply killed hsub
  intro k hk
  rw [iteratedDeriv_sub ((member_smooth hg).of_le (ltInf k).le).contDiffAt
    ((member_smooth hf).of_le (ltInf k).le).contDiffAt]
  by_cases h : k<s
  · rw [mixL he c _ h,hl _ h,sub_self]
  have hh := (frameMul m r c s 0 ⟨k-s,by omega⟩).symm.trans (congrFun hc _)
  simp only [show s+(k-s)=k by omega] at hh
  exact sub_eq_zero.mpr hh

theorem bridge (he : s+r=2*m+2) (v : Fin r → Fn)
    (hv : ∀ j, Member (m+1) (v j)) (hl : ∀ j, vanish s 0 (v j)) (x : ℝ) :
    tau m r x * (block v s 0).det =
      (block (frame m r) s 0).det * (block v 0 x).det := by
  choose c hc using fun j => expand he (hv j) (hl j)
  let M : Sq r := fun i j => c j i
  have rep (k : ℕ) (t : ℝ) : block v k t = block (frame m r) k t * M := by
    ext i j
    change iteratedDeriv (k+i.val) (v j) t = (block (frame m r) k t *ᵥ c j) i
    rw [frameMul,hc]
  rw [tau_eq,rep s,rep 0,det_mul,det_mul]
  ring

theorem tauFree (he : s+r=2*m+2) (h : Free (m+1) s r x) :
    tau m r x ≠ 0 := by
  rw [tau_eq,←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,
      ←Matrix.mulVec_injective_iff_isUnit]
  suffices ∀ c, (block (frame m r) 0 x *ᵥ c) = 0 → c=0 by
    intro c d hh
    exact sub_eq_zero.mp (this _ (by rw [mulVec_sub,hh,sub_self]))
  intro c hc
  obtain ⟨p,q,hp,hq,hh⟩ := (frameMix m r c).1
  have hb : both s r x (wave p q) := by
    rw [hh]
    refine ⟨mixL he c,fun k hk => ?_⟩
    simpa only [zero_add] using
      (frameMul m r c 0 x ⟨k,hk⟩).symm.trans (congrFun hc _)
  obtain ⟨rfl,rfl⟩ := h _ _ hp hq hb
  rw [zero_wave] at hh
  apply Matrix.mulVec_injective_iff_isUnit.mpr (frameH he)
  funext i
  rw [frameMul,←hh,mulVec_zero]
  exact vanish_zero (s+i.val+1) 0 _ (by omega)

theorem noncollision_first (hm : r ≤ m+1) (hr : 2 ≤ r)
    (hx : 0<x) (hu : x ≤ xi m) : tau m r x ≠ 0 :=
  tauFree (s:=2*m+2-r) (by omega)
    (Referee.right_half (by omega) (by omega) hx hu (by omega))

end Osc
