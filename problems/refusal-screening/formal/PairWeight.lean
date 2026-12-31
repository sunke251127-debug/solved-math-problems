import PairLink

namespace Screening.Pairs
open Finset Equiv
def factor (k : ℕ) := 2*4^k*k.factorial
def limit (k : ℕ) := 16*(k-1)^2*lossK k*factor k
def Major (k n H : ℕ) : Prop :=
  ∀ h, k ≤ h → h ≤ n → h + (n-h)*h.choose k ≤ H

variable {k n H h : ℕ}
theorem Major.big (r : Major k n H) (en : 4*k ≤ n) :
    n^(k+1) ≤ factor k * H := by
  let m := n/2
  have l : k ≤ m := by dsimp [m];omega
  have u : m ≤ n := by dsimp [m];omega
  have mh : (n-m)*m.choose k ≤ H := (Nat.le_add_left ..).trans (r m l u)
  have p : n ≤ 4*(m+1-k) := by dsimp [m];omega
  have q : n ≤ 2*(n-m) := by dsimp [m];omega
  have a := m.pow_sub_le_descFactorial k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at a
  calc
    _ = n * n^k := by rw [pow_succ,mul_comm]
    _ ≤ (2*(n-m)) * (4*(m+1-k))^k := Nat.mul_le_mul q (Nat.pow_le_pow_left p k)
    _ ≤ (2*(n-m)) * (4^k*(k.factorial*m.choose k)) := by
      rw [mul_pow];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)
    _ = factor k * ((n-m)*m.choose k) := by unfold factor; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ mh

theorem Major.small (r : Major k n H) (en : 4*k ≤ n)
    (pos : 0 < k) (hp : 8*h ≤ n) : n*h.choose k ≤ H := by
  have z : 0 < factor k := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    (Nat.factorial_pos ..)
  apply Nat.le_of_mul_le_mul_left _ z
  calc
    _ = n * (2 * (4^k * h.descFactorial k)) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; unfold factor; ac_rfl
    _ ≤ n * (2 * (4^k * h^k)) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.descFactorial_le_pow ..)))
    _ ≤ n * (2^k * (4^k * h^k)) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (show 2 ≤ 2^k from by
            obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
            rw [pow_succ]
            have : 0 < (2:ℕ)^i := Nat.pow_pos (by decide)
            omega))
    _ = n * (8*h)^k := by rw [← mul_pow,← mul_pow,← mul_assoc];rfl
    _ ≤ n^(k+1) := by rw [pow_succ, mul_comm (n^k)];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
    _ ≤ _ := r.big en

variable {α : Type} [LinearOrder α] [Fintype α] {F : Fam α} {C : Finset α → Finset α}
variable {v : α} {e : Finset α}

def wid (C : Finset α → Finset α) (e : Finset α) := (e ∪ C e).card
noncomputable def payment (C : Finset α → Finset α) (n H : ℕ) (e : Finset α) :=
  H * (goods e (e ∪ C e)).card - (n-wid C e) * Fintype.card (Perm α)

theorem Sys.sizeCost (s : Sys F C k n) (em : e ∈ F) :
    (wid C e).choose k * (goods e (e ∪ C e)).card = Fintype.card (Perm α) := by
  rw [← s.size e em]
  exact countFirst subset_union_left

omit [Fintype α] in
theorem Sys.widthLow (s : Sys F C k n) (em : e ∈ F) : k ≤ wid C e := by
  rw [←s.size e em];exact card_le_card subset_union_left

theorem Sys.charge (s : Sys F C k n) (em : e ∈ F) (r : Major k n H) :
    wid C e * (goods e (e ∪ C e)).card + (n-wid C e) * Fintype.card (Perm α) ≤
      H * (goods e (e ∪ C e)).card := by
  have t := Nat.mul_le_mul_right (goods e (e ∪ C e)).card
    (r (wid C e) (s.widthLow em) (s.width e em))
  rw [add_mul, mul_assoc (n-_),s.sizeCost em] at t
  exact t

theorem Sys.smallPay (s : Sys F C k n) (em : e ∈ F) (r : Major k n H) (en : 4*k ≤ n)
    (pos : 0 < k) (hp : 8 * wid C e ≤ n) :
    k * Fintype.card (Perm α) ≤ payment C n H e := by
  have t := Nat.mul_le_mul_right (goods e (e ∪ C e)).card (r.small en pos hp)
  rw [mul_assoc,s.sizeCost em] at t
  unfold payment
  apply Nat.le_sub_of_add_le
  rw [←add_mul]
  have := s.widthLow em
  exact (Nat.mul_le_mul_right _ (by omega : k+(n-wid C e) ≤ n)).trans t

end Screening.Pairs
