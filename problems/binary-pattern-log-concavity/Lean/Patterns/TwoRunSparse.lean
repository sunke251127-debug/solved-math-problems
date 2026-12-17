import Patterns.CutoffConstant

namespace Patterns.TwoRun

/-- The adjacent-binomial identities leave a factor e(e-1)/((e+1)(e+2))
with e = n-(2k+1). Work without division to cover the upper endpoint. -/
private theorem sparse_product (n k : ℕ) (hk : 1 ≤ k) (hi : 2*k+1 ≤ n) :
    n.choose (2*(k-1)+1) * n.choose (2*(k+1)+1) * ((2*k+2)*(2*k+3)) <
      (2*k+1)*(2*k) * (n.choose (2*k+1))^2 := by
  let e := n-(2*k+1)
  have ha := Nat.choose_succ_right_eq n (2*(k-1)+1)
  have hb := Nat.choose_succ_right_eq n (2*k)
  have hc := Nat.choose_succ_right_eq n (2*k+1)
  have hd := Nat.choose_succ_right_eq n (2*k+2)
  rw [show 2*(k-1)+1+1=2*k by omega, show n-(2*(k-1)+1)=e+2 by omega] at ha
  rw [show n-2*k=e+1 by omega] at hb
  rw [show n-(2*k+2)=e-1 by omega] at hd
  have left : n.choose (2*(k-1)+1) * ((e+1)*(e+2)) =
      n.choose (2*k+1) * ((2*k+1)*(2*k)) := by
    nlinarith only [congrArg (· * (e+1)) ha, congrArg (· * (2*k)) hb]
  have right : n.choose (2*(k+1)+1) * ((2*k+2)*(2*k+3)) =
      n.choose (2*k+1) * (e*(e-1)) := by
    rw [show 2*(k+1)+1=2*k+3 by omega]
    change n.choose (2*k+2) * (2*k+2) = n.choose (2*k+1) * e at hc
    nlinarith only [congrArg (· * (e-1)) hc, congrArg (· * (2*k+2)) hd]
  have hu := Nat.choose_pos hi
  have hstrict : e*(e-1) < (e+1)*(e+2) := by
    exact (Nat.mul_le_mul_left e (Nat.sub_le e 1)).trans_lt (by nlinarith)
  apply Nat.lt_of_mul_lt_mul_right (a := (e+1)*(e+2))
  calc
    _ = (n.choose (2*(k-1)+1) * ((e+1)*(e+2))) *
        (n.choose (2*(k+1)+1) * ((2*k+2)*(2*k+3))) := by ring
    _ = (2*k+1)*(2*k) * (n.choose (2*k+1))^2 * (e*(e-1)) := by
      rw [left, right]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hstrict (by positivity)

/-- The odd-indexed subsequence of a binomial row has a uniform gap
of at least 7/5, with strictness at every finite length. -/
private theorem sparse_gap_strong (n k : ℕ) (hk : 1 ≤ k) (hi : 2*k+1 ≤ n) :
    (7/5 : ℝ) < ((k : ℝ)+1) * (1 - (n.choose (2*(k-1)+1) : ℝ) *
      (n.choose (2*(k+1)+1) : ℝ) / (n.choose (2*k+1) : ℝ)^2) := by
  have hu : 0 < (n.choose (2*k+1) : ℝ) := by exact_mod_cast Nat.choose_pos hi
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hr : (n.choose (2*(k-1)+1) : ℝ) * (n.choose (2*(k+1)+1) : ℝ) /
      (n.choose (2*k+1) : ℝ)^2 <
      (2*(k : ℝ)+1)*(2*k) / ((2*k+2)*(2*k+3)) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    exact_mod_cast sparse_product n k hk hi
  calc
    _ ≤ (4*(k : ℝ)+3)/(2*k+3) := by
      apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
      linarith
    _ = ((k : ℝ)+1)*(1-(2*k+1)*(2*k)/((2*k+2)*(2*k+3))) := by
      field_simp
      ring
    _ < _ := mul_lt_mul_of_pos_left (sub_lt_sub_left hr 1) (by positivity)

/-- Uniform bound for the sparse regime where the longer factor cannot occur. -/
theorem sparse_gap (n k : ℕ) (hk : 1 ≤ k) (hi : 2*k+1 ≤ n) :
    (5/4 : ℝ) < ((k : ℝ)+1) * (1 - (n.choose (2*(k-1)+1) : ℝ) *
      (n.choose (2*(k+1)+1) : ℝ) / (n.choose (2*k+1) : ℝ)^2) :=
  lt_trans (by norm_num : (5/4 : ℝ) < 7/5) (sparse_gap_strong n k hk hi)

end Patterns.TwoRun
