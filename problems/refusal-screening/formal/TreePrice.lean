import TreeCore

namespace Screening.TreeTests

theorem pay_delta (a d : ℕ) (p : 0<a) : a+d ≤ a*2^d := by
  induction d with
  | zero => simp
  | succ d h =>
    rw [Nat.pow_succ,← Nat.mul_assoc]
    omega

theorem width_lower {m n k w : ℕ} (wm : w ≤ m) (kn : k ≤ n)
    (cover : 2^m ≤ k*2^w) (residual : 2^(m+1) ≤ k*2^w+2^(n-k))
    (polar : k+2*m ≤ 2*n) :
    m + 2^(m-w) ≤ n := by
  have cap : 2^m = 2^(m-w)*2^w := by rw [← Nat.pow_add,Nat.sub_add_cancel wm]
  have cnt : 2^(m-w) ≤ k :=
    Nat.le_of_mul_le_mul_right (cap.ge.trans cover) (Nat.pow_pos (by decide))
  by_cases big : 2*2^(m-w) ≤ k
  · omega
  let d := k-2^(m-w)
  let a := 2^(m-w)-d
  have j : 0<a := by unfold a d; omega
  have q : a+d=2^(m-w) := by unfold a d; omega
  have s : a+k=2*2^(m-w) := by unfold a d; omega
  have t : a*2^w+k*2^w=2^(m+1) := by
    rw [← Nat.add_mul,s,Nat.mul_assoc,← cap,Nat.pow_succ,Nat.mul_comm]
  have v : a*2^w ≤ 2^(n-k) := by omega
  have h : 2^m ≤ 2^(n-k+d) := calc
    _ = (a+d)*2^w := by rw [q,← cap]
    _ ≤ a*2^d*2^w := Nat.mul_le_mul_right _ (pay_delta a d j)
    _ = a*2^w*2^d := by rw [Nat.mul_right_comm]
    _ ≤ _ := by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ v
  have r : m ≤ n-k+d := by
    by_contra no
    exact (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : n-k+d<m)).not_ge h
  unfold d at r
  omega

theorem simulate_step (j t : ℕ) (p : 1 ≤ t) :
    j+2^j*(t+1) ≤ j+1+2^(j+1)*t := by
  have h := Nat.mul_le_mul_left (2^j) p
  rw [Nat.pow_succ,Nat.mul_right_comm, Nat.mul_succ]
  omega

theorem simulate_max (j t : ℕ) (p : 1 ≤ t) :
    j+2^j*t ≤ j+t-1+2^(j+t-1) := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    by_cases h : 1 ≤ t
    · have e := (simulate_step j t h).trans (ih (j+1) h)
      rwa [show j+t.succ=j+1+t by omega]
    have v : t=0 := by omega
    subst t
    simp

theorem simulate_bound {j t q : ℕ} (budget : j+t ≤ q) (p : 1 ≤ q) :
    j+2^j*t ≤ q-1+2^(q-1) := by
  by_cases w : 1 ≤ t
  · exact (simulate_max j t w).trans (Nat.add_le_add (by omega)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have v : t=0 := by omega
  have e : 0<2^(q-1) := Nat.pow_pos (by decide)
  rw [v,Nat.mul_zero]
  omega

end Screening.TreeTests
