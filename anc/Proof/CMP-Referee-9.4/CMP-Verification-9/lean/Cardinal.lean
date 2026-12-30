import Products
open Finset CMP Real
noncomputable section
namespace Audit
set_option maxHeartbeats 1600000
variable {b p : ℕ}

def omitAt (i j : ℕ) := if j < i then j else j+1
def diff (i j : ℕ) := |(i:ℝ)-(omitAt i j:ℝ)|

theorem factprod (i : ℕ) : (∏ j ∈ range i, ((j:ℝ)+1)) = i.factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [prod_range_succ,ih,Nat.factorial_succ]
    push_cast;ring

theorem distances (i p : ℕ) (hi : i ≤ p) :
    (∏ j ∈ range p, diff i j) = (i.factorial:ℝ)*(p-i).factorial := by
  induction p,hi using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,Nat.factorial_zero,Nat.cast_one,mul_one,←factprod,←prod_range_reflect]
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have h' : i-1-j < i := by omega
    rw [diff,omitAt,if_pos h',abs_of_nonneg (sub_nonneg.mpr
      (show (↑(i-1-j:ℕ):ℝ) ≤ i by exact_mod_cast h'.le))]
    rw [sub_eq_iff_eq_add]
    exact_mod_cast (show i = j+1+(i-1-j) by omega)
  | succ k hk ih =>
    have hd : diff i k = ((k-i:ℕ):ℝ)+1 := by
      rw [diff,omitAt,if_neg (by omega),abs_sub_comm,abs_of_nonneg
        (sub_nonneg.mpr (show (i:ℝ) ≤ ↑(k+1:ℕ) by exact_mod_cast (by omega : i ≤ k+1)))]
      push_cast [Nat.cast_sub hk];ring
    rw [prod_range_succ,ih,hd,Nat.succ_sub hk,Nat.factorial_succ]
    push_cast;ring

theorem bprod (b p : ℕ) (hp : p ≤ n b) :
    (∏ j ∈ range p, bf b j) ≤ B b := by
  have aux (k : ℕ) (hk : p ≤ k) (hu : k ≤ n b) :
      (∏ j ∈ range p, bf b j) ≤ ∏ j ∈ range k, bf b j := by
    induction k,hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      have he : (k:ℝ) ≤ d b := (show (k:ℝ) ≤ n b by exact_mod_cast (by omega : k ≤ n b)).trans (nd' b)
      have hp' : 1 ≤ bf b k := by
        have hr := rp b
        exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr he) (by positivity))
      rw [prod_range_succ]
      apply (ih (by omega)).trans
      exact le_mul_of_one_le_right (prod_nonneg fun j hj =>
        bpos b j ((mem_range.mp hj).trans_le (by omega))) hp'
  exact aux _ hp le_rfl

def minus (N : Nodes b p) (i : ℕ) (s : ℝ) :=
  ∏ j ∈ range p, (s-pole N.X (N.y (omitAt i j))) /
    (pole N.X (N.y i)-pole N.X (N.y (omitAt i j)))
def term (b p i : ℕ) := (d b-i)^p/((i.factorial:ℝ)*(p-i).factorial)

theorem minus_bound (N : Nodes b p) (i : ℕ) (hi : i ≤ p) (s : ℝ)
    (hs : 1/3 ≤ s) (hs' : s ≤ 1+N.X/G b) :
    |minus N i s| ≤ term b p i * B b := by
  have hn := (N.yp i hi).le.trans (yn N i hi)
  rw [minus,Finset.abs_prod]
  calc
    _ ≤ ∏ j ∈ range p, ((d b-i)/diff i j * bf b j) := by
      apply prod_le_prod (fun _ _ => abs_nonneg _)
      intro j hj
      have hj' := mem_range.mp hj
      have he : j ≤ omitAt i j ∧ omitAt i j ≤ p ∧ i ≠ omitAt i j := by
        unfold omitAt;split <;> omega
      refine (negOne N i (omitAt i j) hi he.2.1 he.2.2 s hs hs').trans ?_
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hn (abs_nonneg _))
      unfold bf
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (sub_le_sub_left (by exact_mod_cast he.1) _) (Gp N.big).le)
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_div_distrib,prod_const,card_range,distances i p hi]
      exact mul_le_mul_of_nonneg_left (bprod b p (plen N)) (by positivity)

def plus (N : Nodes b p) (i : ℕ) (s : ℝ) :=
  ∏ j ∈ range (l b), (z N j-s)/(z N j-pole N.X (N.y i))
def degree (b p : ℕ) := b-1-p-l b
def Q (N : Nodes b p) (i : ℕ) (s : ℝ) := minus N i s * plus N i s *
  (C (χ N.X (G b) s) (degree b p) /
    C (χ N.X (G b) (pole N.X (N.y i))) (degree b p))
def M (b p i : ℕ) := term b p i*B b*A b*(1/T b)
def survives (N : Nodes b p) (s : ℝ) : Prop :=
  1/3 ≤ s ∧ s ≤ 1+N.X/G b ∧ ∀ j < l b, s ≤ z N j

theorem Q_bound (N : Nodes b p) (i : ℕ) (hi : i ≤ p) (s : ℝ)
    (hs : survives N s) : |Q N i s| ≤ M b p i := by
  have hm := minus_bound N i hi s hs.1 hs.2.1
  have ha : |plus N i s| ≤ A b := by
    rw [plus,Finset.abs_prod,A]
    exact prod_le_prod (fun _ _ => abs_nonneg _) (fun j hj =>
      posOne N i j hi (mem_range.mp hj) s hs.1 (hs.2.2 _ (mem_range.mp hj)))
  have hn : h b ≤ degree b p := by unfold h degree; have := plen N;omega
  have ht := suppress b _ hn _ _ _ s N.x0 (Gp N.big) (N.yp i hi) (N.top i hi)
    (relative N i hi) hs.1 hs.2.1
  rw [Q,abs_mul,abs_mul]
  have hu := mul_le_mul hm ha (abs_nonneg _) ((abs_nonneg _).trans hm)
  exact mul_le_mul hu ht (abs_nonneg _) ((by positivity : 0 ≤ |minus N i s| * |plus N i s|).trans hu)

theorem A_pos (b : ℕ) : 0 ≤ A b := by
  have hs := (sigbounds b).1
  unfold A af g
  exact prod_nonneg fun _ _ => by positivity
theorem B_pos (b : ℕ) : 0 ≤ B b := prod_nonneg fun i hi => bpos b i (mem_range.mp hi)

theorem envelope (N : Nodes b p) :
    (∑ i ∈ range (p+1), M b p i)*T b ≤ A b*B b*F (d b) (n b) := by
  have ht := T_pos b
  unfold M
  rw [←sum_mul,←sum_mul,←sum_mul,show (∑ i ∈ range (p+1), term b p i) = F (d b) p from rfl]
  rw [mul_assoc,one_div,inv_mul_cancel₀ ht.ne',mul_one]
  have hu := mul_le_mul_of_nonneg_left (F_le _ _ _ (plen N) (nd' b))
    (mul_nonneg (A_pos b) (B_pos b))
  linarith
end Audit
