import Envelopes
open CMP CMP.Caps Finset Real
noncomputable section
namespace Audit
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

def u (b : ℕ) := 17*b
def v (b : ℕ) := if b ≤ 30 then 67 else if b ≤ 62 then 83 else 89
def w (b : ℕ) := u b * v b
def n (b : ℕ) := w b / 5000
def l (b : ℕ) := (3*b+9)/10
def h (b : ℕ) := b-1-n b-l b
def g (b : ℕ) := (u b:ℝ)/50
def R (b : ℕ) := (v b:ℝ)/100
def d (b : ℕ) := (w b:ℝ)/5000
def sig (b : ℕ) : ℝ := if b ≤ 10 then 1/10 else 1/2
def rho (b : ℕ) : ℝ := if b ≤ 10 then 9/2 else 7/2
def af (b j : ℕ) := (3*g b+2*sig b*j)/(3*g b+3*j)
def bf (b j : ℕ) := 1+(d b-j)/(R b*l b)
def A (b : ℕ) := ∏ j ∈ range (l b), af b j
def B (b : ℕ) := ∏ j ∈ range (n b), bf b j
def T (b : ℕ) := max 1 ((rho b)^(h b)/2)
def S₀ (b : ℕ) :=
  g b^3/(1-sig b)*(1/(l b:ℝ)^3+1/(2*(l b:ℝ)^2))+
  sig b*g b^2/(1-sig b)*(1/(l b:ℝ)^2+1/(l b:ℝ))+
  22*g b/7*(sig b/(1-sig b))^2
def S (b : ℕ) := if b ≤ 10 then S₀ b else 3*(b:ℝ)
def E (b : ℕ) := S b * (A b * B b * F (d b) (n b) / T b)^2

theorem d_eq (b : ℕ) : d b = g b * R b := by
  unfold d g R w
  push_cast
  ring

theorem nd (b : ℕ) : 5000*n b ≤ w b := Nat.mul_div_le _ _
theorem nd' (b : ℕ) : (n b:ℝ) ≤ d b := by
  rw [d, le_div_iff₀ (by norm_num),mul_comm]
  exact_mod_cast nd b

theorem lp (a c m : ℕ) : (linearProd a c m : ℝ) =
    ∏ j ∈ range m, ((a:ℝ)+c*j) := by
  induction m with
  | zero => simp [linearProd]
  | succ i ih =>
    rw [linearProd,prod_range_succ]
    push_cast
    rw [ih,mul_comm]

theorem dp (a c m : ℕ) (ha : c*m ≤ a) : (downProd a c m : ℝ) =
    ∏ j ∈ range m, ((a:ℝ)-c*j) := by
  induction m with
  | zero => simp [downProd]
  | succ i ih =>
    have hi : c*i ≤ a := (Nat.mul_le_mul_left c (Nat.le_succ i)).trans ha
    rw [downProd,prod_range_succ]
    push_cast [Nat.cast_sub hi]
    rw [ih hi,mul_comm]

theorem fac_eq (p : ℕ) : fac p = p.factorial := by
  induction p with
  | zero => rfl
  | succ p ih => rw [fac,Nat.factorial_succ,ih]

theorem sum_eq (p y i : ℕ) (hi : i ≤ p) :
    fsum p y i (p.choose i) =
    ∑ j ∈ range (i+1), (p.choose j)*(y-5000*j)^p := by
  induction i with
  | zero => simp [fsum]
  | succ i ih =>
    rw [fsum,sum_range_succ _ (i+1), Nat.choose_succ_right_eq,
      Nat.mul_div_cancel _ (by omega : 0 < p-i),ih (by omega),add_comm]

theorem F_eq (b : ℕ) :
    F (d b) (n b) = (fsum (n b) (w b) (n b) 1:ℝ) /
      ((5000^(n b)*fac (n b):ℕ):ℝ) := by
  have hs := sum_eq (n b) (w b) (n b) le_rfl
  rw [Nat.choose_self] at hs
  rw [hs,fac_eq,F]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hin : i ≤ n b := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hw := (Nat.mul_le_mul_left 5000 hin).trans (nd b)
  have hc : ((n b).choose i:ℝ)*i.factorial*(n b-i).factorial = (n b).factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  rw [Nat.cast_sub hw, d, show (w b:ℝ)/5000-i = (w b-5000*(i:ℝ))/5000 by ring, div_pow]
  push_cast
  rw [div_div,div_eq_div_iff (by positivity) (by positivity)]
  rw [←hc]
  ring

theorem A_eq (b : ℕ) (hb : 2 ≤ b) : A b =
    (linearProd (3*u b) (if b ≤ 10 then 10 else 50) (l b):ℝ) /
    (linearProd (3*u b) 150 (l b):ℝ) := by
  rw [A,lp,lp,←prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hu : 0 < u b := by unfold u; omega
  unfold af g sig
  split <;> push_cast <;> field_simp <;> ring

theorem B_eq (b : ℕ) (hb : 2 ≤ b) : B b =
    (downProd ((u b+50*l b)*v b) 5000 (n b):ℝ) /
    (((50*l b*v b)^(n b):ℕ):ℝ) := by
  have hd : 5000*n b ≤ (u b+50*l b)*v b :=
    (nd b).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hl : 0 < l b := by unfold l; omega
  have hv : 0 < v b := by unfold v; split_ifs <;> decide
  rw [B,dp _ _ _ hd,Nat.cast_pow]
  rw [←show (∏ _j ∈ range (n b), ((50*l b*v b:ℕ):ℝ)) =
    ((50*l b*v b:ℕ):ℝ)^(n b) by rw [prod_const,card_range],←prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold bf d w R
  push_cast
  field_simp
  ring

theorem T_eq (b : ℕ) : T b =
    (max (2^(h b+1)) ((if b ≤ 10 then 9 else 7)^(h b)):ℕ) /
    ((2^(h b+1):ℕ):ℝ) := by
  rw [T,Nat.cast_max,Nat.cast_pow,Nat.cast_pow, ←max_div_div_right (by positivity)]
  rw [div_self (by positivity)]
  unfold rho
  split <;> push_cast <;> rw [div_pow,pow_succ,div_div]

theorem S_eq (b : ℕ) (hb : 2 ≤ b) : S b =
    ((if b ≤ 10 then 630*u b^3*(l b+2)+126*u b^2*50*l b*(l b+1)+44*u b*50^2*l b^3
      else 3*b:ℕ):ℝ) / ((if b ≤ 10 then 2*7*81*(50*l b)^3 else 1:ℕ):ℝ) := by
  have hl : 0 < l b := by unfold l; omega
  unfold S S₀ g sig
  split <;> push_cast <;> field_simp; ring

theorem transport (ns ds nf df na da nb db nt dt : ℕ)
    (hk : 5*ns*(nf*na*nb*dt)^2 < 4*ds*(df*da*db*nt)^2) :
    (ns:ℝ)/ds*((na:ℝ)/da*(nb/db)*(nf/df)/(nt/dt))^2 < 4/5 := by
  have hk' : 5*(ns:ℝ)*(nf*(na:ℝ)*nb*dt)^2 < 4*(ds:ℝ)*(df*(da:ℝ)*db*nt)^2 :=
    by exact_mod_cast hk
  have hd : 0 < (ds:ℝ)*(da*(db:ℝ)*df*nt)^2 := by
    have ht := lt_of_le_of_lt (by positivity : (0:ℝ) ≤ 5*ns*(nf*(na:ℝ)*nb*dt)^2) hk'
    linarith
  rw [div_mul_div_comm,div_mul_div_comm,div_div_div_eq, div_pow,div_mul_div_comm]
  rw [div_lt_div_iff₀ hd (by norm_num)]
  linarith

theorem finite (b : ℕ) (hb : 2 ≤ b) (hi : b < 500) :
    n b+l b+1 ≤ b ∧ E b < 4/5 := by
  have hv := finite_range b hb hi
  unfold valid at hv
  dsimp only at hv
  have hh := of_decide_eq_true hv
  refine ⟨hh.1,?_⟩
  rw [E,S_eq b hb,A_eq b hb,B_eq b hb,F_eq,T_eq]
  exact transport _ _ _ _ _ _ _ _ _ _ hh.2.2
end Audit
