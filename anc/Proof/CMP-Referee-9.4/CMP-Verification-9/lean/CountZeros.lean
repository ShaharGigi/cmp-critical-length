import RolleStep
open Complex Polynomial CMP6.Fourier CMP7
open scoped ContDiff
noncomputable section
namespace CMP8
set_option maxHeartbeats 1200000

open Set
-- A certificate uses a strictly increasing list of nodes. Each node
-- contributes a positive number of vanishing derivatives starting at order zero.
inductive Zeros (f : RF) : Set ℝ → ℕ → Prop
  | nil (S) : Zeros f S 0
  | cons {S : Set ℝ} {x : ℝ} {k m : ℕ} (hx : x ∈ S) (hv : jets (k+1) x f)
      (tail : Zeros f (S ∩ Ioi x) m) : Zeros f S (k+1+m)

variable {S T : Set ℝ} {f h : RF} {n k : ℕ} {l b x : ℝ}
theorem z_mono (z : Zeros f S n) (hs : S ⊆ T) : Zeros f T n := by
  induction z generalizing T with
  | nil => exact .nil _
  | cons hx hv _ ih => exact .cons (hs hx) hv (ih (fun _ h => ⟨hs h.1,h.2⟩))

theorem z_first (z : Zeros f S n) (hn : 0<n) : ∃ t ∈ S, f t=0 := by
  cases z with
  | nil => omega
  | cons hx hv _ => exact ⟨_,hx,hv 0 (by omega)⟩

theorem z_prepend (hx : x ∈ Ioo l b) (hv : jets k x f) (z : Zeros f (Ioo x b) n) :
    Zeros f (Ioo l b) (k+n) := by
  cases k with
  | zero => rw [zero_add];exact z_mono z (fun _ ht => ⟨hx.1.trans ht.1,ht.2⟩)
  | succ k =>
    exact .cons hx hv (z_mono z (fun _ ht => ⟨⟨hx.1.trans ht.1,ht.2⟩,ht.1⟩))

theorem z_descend (hh : Sm h) (hf : Sm f) (hn : ∀ t ∈ Ioo l b, h t≠0)
    (z : Zeros f S n) (hs : S ⊆ Ioo l b) (hp : 0<n) :
    ∃ x ∈ S, f x=0 ∧ ∀ d < x, Zeros (wr h f) (Ioo d b) (n-1) := by
  induction z with
  | nil => omega
  | @cons S x k m hx hv tail ih =>
    have hx0 : f x=0 := hv 0 (by omega)
    refine ⟨x,hx,hx0,fun d hd => ?_⟩
    have hx' := hs hx
    rw [show k+1+m-1=k+m by omega]
    apply z_prepend (x:=x) ⟨hd,hx'.2⟩ (wr_loss hh hf hv)
    by_cases hm : m=0
    · subst m;exact .nil _
    obtain ⟨y,hy,hy0,hy'⟩ := ih (fun _ h => hs h.1) (by omega)
    have hi : ∀ t ∈ Icc x y, h t≠0 :=
      fun t ht => hn t ⟨hx'.1.trans_le ht.1,ht.2.trans_lt (hs hy.1).2⟩
    obtain ⟨u,hu,hu0⟩ := rolle hh hf hi hy.2 hx0 hy0
    have h1 : jets 1 u (wr h f) := by
      intro i hlt
      rw [show i=0 by omega,iteratedDeriv_zero];exact hu0
    have ha := z_prepend (l:=x) (x:=u) ⟨hu.1,hu.2.trans (hs hy.1).2⟩ h1 (hy' u hu.2)
    rwa [show 1+(m-1)=m by omega] at ha

theorem z_translate (a : ℝ) (z : Zeros f S n) (hs : ∀ x ∈ S, x-a ∈ T) :
    Zeros (fun t => f (t+a)) T n := by
  induction z generalizing T with
  | nil => exact .nil _
  | @cons S x k m hx hv _ ih =>
    refine .cons (hs x hx) (fun j hj => ?_) (ih ?_)
    · rw [iteratedDeriv_comp_add_const]
      dsimp only;rw [sub_add_cancel];exact hv j hj
    exact fun y hy => ⟨hs y hy.1,sub_lt_sub_right hy.2 a⟩
end CMP8
