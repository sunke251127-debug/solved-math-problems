import Patterns.NestedSupport
import Patterns.NestedLimit

/-! The chain with no extras. Selecting the gaps at which the bit
changes gives an even or odd subsequence of Pascal's triangle. -/

noncomputable section
open Filter Topology
namespace Patterns.Nested
open Chain

variable (p : Chain)

private theorem plain_rows (z : ℝ) (n k : ℕ) :
    p.A false 0 z n k = (n.choose (2*k+1) : ℝ) ∧
    p.B false 0 z n k = (n.choose (2*k) : ℝ) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [A_init, B_init, Nat.choose_eq_zero_of_lt, Nat.mul_succ]
  | succ n ih =>
    constructor
    · have ha := p.A_succ false 0 n k z
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, (ih k).1, (ih k).2] at ha
      rw [Nat.choose_succ_succ, Nat.cast_add]
      linarith
    · cases k with
      | zero => simp [B_zero]
      | succ k =>
        rw [B_succ, (ih k).1, (ih (k+1)).2, show 2*(k+1)=2*k+1+1 by omega,
          Nat.choose_succ_succ, Nat.cast_add]

def index (base : Bool) (k : ℕ) := 2*k+base.toNat

theorem Chain.plain_count (p : Chain) (base u : Bool) (z : ℝ) (n k : ℕ) (hn : 1 ≤ n) :
    p.count base u 0 z n k = (n.choose (index base k) : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ m, n=m+1 := ⟨n-1, by omega⟩
  have e : p.count base u 0 z (n+1) k = p.count base false 0 z (n+1) k := rfl
  rw [e]
  cases base
  · rw [count_up, (plain_rows p z n k).2]
    cases k with
    | zero => simp [index]
    | succ k =>
      rw [if_neg (by omega), Nat.add_one_sub_one, (plain_rows p z n k).1]
      simp only [index, Bool.toNat_false, Nat.add_zero, show 2*(k+1)=2*k+1+1 by omega,
        Nat.choose_succ_succ, Nat.cast_add]
  · have h := p.count_opposite false 0 n k z
    rw [Bool.not_false] at h
    rw [h, (plain_rows p z n k).1, (plain_rows p z n k).2]
    simp only [index, Bool.toNat_true, Nat.choose_succ_succ, Nat.cast_add]
    ring

def plainBound (base : Bool) (k : ℕ) : ℝ :=
  if base then 2 - 3/(2*(k : ℝ)+3) else 2 - 1/(2*(k : ℝ)+1)

private theorem choose_identity (r n : ℕ) (hi : r+2 ≤ n) :
    let e := n-(r+2)
    n.choose r * n.choose (r+4) * ((r+3)*(r+4)) * ((e+1)*(e+2)) =
      (r+1)*(r+2)*(n.choose (r+2))^2 * (e*(e-1)) := by
  let e := n-(r+2)
  have ha := Nat.choose_succ_right_eq n r
  have hb := Nat.choose_succ_right_eq n (r+1)
  have hc := Nat.choose_succ_right_eq n (r+2)
  have hd := Nat.choose_succ_right_eq n (r+3)
  rw [show n-r=e+2 by omega] at ha
  rw [show n-(r+1)=e+1 by omega] at hb
  rw [show n-(r+3)=e-1 by omega] at hd
  have left : n.choose r * ((e+1)*(e+2)) =
      n.choose (r+2) * ((r+1)*(r+2)) := by
    nlinarith only [congrArg (· * (e+1)) ha, congrArg (· * (r+1)) hb]
  have right : n.choose (r+4) * ((r+3)*(r+4)) =
      n.choose (r+2) * (e*(e-1)) := by
    change n.choose (r+3) * (r+3) = n.choose (r+2) * e at hc
    nlinarith only [congrArg (· * (e-1)) hc, congrArg (· * (r+3)) hd]
  calc
    _ = (n.choose r * ((e+1)*(e+2))) * (n.choose (r+4) * ((r+3)*(r+4))) := by ring
    _ = _ := by rw [left, right]; dsimp [e]; ring

private def frac (r : ℕ) : ℝ :=
  ((r : ℝ)+1)*(r+2)/((r+3)*(r+4))

private def remFrac (e : ℕ) : ℝ :=
  (e : ℝ)*((e-1 : ℕ) : ℝ)/((e+1)*(e+2))

private theorem ratio (r n : ℕ) (hi : r+2 ≤ n) :
    (n.choose r : ℝ) * n.choose (r+4) / (n.choose (r+2) : ℝ)^2 =
      frac r * remFrac (n-(r+2)) := by
  have hb : 0 < (n.choose (r+2) : ℝ) := by exact_mod_cast Nat.choose_pos hi
  rw [frac, remFrac, div_mul_div_comm,
    div_eq_div_iff (by positivity) (by positivity), ← mul_assoc,
    mul_assoc (((r : ℝ)+1)*(r+2)) _ _, mul_comm _ ((n.choose (r+2) : ℝ)^2), ← mul_assoc]
  norm_cast
  convert choose_identity r n hi using 1 <;> ring

private theorem plain_gap (base u : Bool) (z : ℝ) (n k : ℕ) (hk : 1 ≤ k)
    (hi : index base k ≤ n) :
    p.gap base u 0 z false n k = ((k : ℝ)+1) *
      (1 - frac (index base (k-1)) * remFrac (n-index base k)) := by
  have h₁ : index base k = index base (k-1)+2 := by unfold index; omega
  have h₂ : index base (k+1) = index base (k-1)+4 := by unfold index; omega
  have hn : 1 ≤ n := by omega
  simp only [gap, Bool.false_eq_true, if_false, p.plain_count _ _ _ _ _ hn, h₁, h₂]
  rw [ratio _ _ (by omega)]

private theorem bound_eq (base : Bool) (k : ℕ) (hk : 1 ≤ k) :
    plainBound base k = ((k : ℝ)+1)*(1-frac (index base (k-1))) := by
  obtain ⟨j, rfl⟩ : ∃ j, k=j+1 := ⟨k-1, by omega⟩
  cases base <;> simp [plainBound, frac, index] <;> field_simp <;> ring

theorem Chain.plain_strict (p : Chain) (base u : Bool) (z : ℝ) (n k : ℕ) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hu : 0 < p.count base u 0 z n k) :
    plainBound base k < p.gap base u 0 z false n k := by
  have hi : index base k ≤ n := by
    by_contra! h
    rw [p.plain_count _ _ _ _ _ hn, Nat.choose_eq_zero_of_lt h, Nat.cast_zero] at hu
    exact hu.false
  rw [bound_eq base k hk, plain_gap p base u z n k hk hi]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply sub_lt_sub_left
  have hp : 0 < frac (index base (k-1)) := by unfold frac; positivity
  apply mul_lt_of_lt_one_right hp
  unfold remFrac
  rw [div_lt_one (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_left (n-index base k) (Nat.sub_le _ 1)).trans_lt
    (by nlinarith : (n-index base k)*(n-index base k) < (n-index base k+1)*(n-index base k+2))

private theorem rem_limit (a : ℕ) :
    Tendsto (fun n => remFrac (n-a)) atTop (𝓝 1) := by
  have hd : Tendsto (fun n : ℕ => n-a) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (a+b)] with n hn
    omega
  have he (r : ℝ) := (tendsto_const_div_atTop_nhds_zero_nat r).comp hd
  have h₁ : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (h₁.sub (he 1)).div ((h₁.add (he 1)).mul (h₁.add (he 2))) (by norm_num)
  simp only [sub_zero, add_zero, mul_one, div_one, Function.comp_apply] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (a+1)] with n hn
  have he' : 1 ≤ n-a := by omega
  have hp : 0 < ((n-a : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-a from he')
  rw [Pi.div_apply, remFrac, Nat.cast_sub he', Nat.cast_one]
  field_simp

theorem Chain.plain_limit (p : Chain) (base u : Bool) (z : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n => p.gap base u 0 z false n k) atTop (𝓝 (plainBound base k)) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    ((rem_limit (index base k)).const_mul (frac (index base (k-1))))).const_mul ((k : ℝ)+1)
  rw [mul_one, ← bound_eq base k hk] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (index base k)] with n hn
  exact (plain_gap p base u z n k hk hn).symm

theorem plain_mono (base : Bool) : Monotone (plainBound base) := by
  intro a b h
  have hab : (a : ℝ) ≤ b := by exact_mod_cast h
  cases base <;> simp only [plainBound, Bool.false_eq_true, if_false, if_true] <;>
    apply sub_le_sub_left <;> apply div_le_div_of_nonneg_left (by norm_num) (by positivity) <;>
    linarith

theorem plain_gt_one (base : Bool) (k : ℕ) (hk : 1 ≤ k) :
    1 < plainBound base k := by
  apply lt_of_lt_of_le _ (plain_mono base hk)
  cases base <;> norm_num [plainBound]

theorem Chain.plain_sInf (p : Chain) (base u : Bool) (z : ℝ) (K : ℕ) (hK : 1 ≤ K) :
    sInf {x : ℝ | ∃ n k, 1 ≤ n ∧ K ≤ k ∧ 0 < p.count base u 0 z n k ∧
      x = p.gap base u 0 z false n k} = plainBound base K := by
  have hs (n : ℕ) (hn : 1 ≤ n) (hi : index base K ≤ n) :
      0 < p.count base u 0 z n K := by
    rw [p.plain_count _ _ _ _ _ hn]
    exact_mod_cast Nat.choose_pos hi
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact ⟨_, index base K+1, K, by omega, le_rfl, hs _ (by omega) (by omega), rfl⟩
  · rintro _ ⟨n,k,hn,hk,hu,rfl⟩
    exact (plain_mono base hk).trans (p.plain_strict base u z n k hn (by omega) hu).le
  · intro x hx
    obtain ⟨n, hn, hl⟩ := ((eventually_ge_atTop (index base K+1)).and
      ((p.plain_limit base u z K hK).eventually_lt_const hx)).exists
    exact ⟨_, ⟨n,K, by omega, le_rfl, hs _ (by omega) (by omega), rfl⟩, hl⟩

end Patterns.Nested
