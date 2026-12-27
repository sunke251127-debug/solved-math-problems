import Patterns.LongPatternBinomial

/-!
# A binomial weight and its two adjacent ratios

The middle count contains ways T b. The right neighbor replaces
T,b by T+2,b-2. Clearing these two shifts leaves just mass T b.
All comparisons in this part take place in the natural numbers.
-/

noncomputable section
namespace Patterns.Weighted.Recovery

def ways (T b : ℕ) := (T+b).choose T

def mass (T b : ℕ) := (T+1)*(T+2)*ways T b

theorem ways_pos (T b : ℕ) : 0 < ways T b :=
  Nat.choose_pos (by omega : T ≤ T+b)

theorem ways_comm (T b : ℕ) : ways T b = ways b T := by
  rw [ways,ways,Nat.choose_symm_add,Nat.add_comm T b]

theorem ways_mono (T b : ℕ) : ways T b ≤ ways (T+1) b := by
  rw [ways,ways,Nat.choose_symm_add,Nat.choose_symm_add (a:=T+1)]
  exact Nat.choose_le_choose b (by omega)

theorem ways_step (T b : ℕ) : ways T (b+1)*(b+1) = ways T b*(T+b+1) := by
  have h := Nat.choose_mul_succ_eq (T+b) T
  rw [show T+b+1-T = b+1 by omega] at h
  rw [ways,ways,← Nat.add_assoc,h]

theorem mass_step (T b : ℕ) : mass T (b+1)*(b+1) = mass T b*(T+b+1) := by
  rw [mass,mass,Nat.mul_assoc _ (ways _ _),ways_step,Nat.mul_assoc _ (ways T b)]

theorem right_shift (T : ℕ) {b : ℕ} (hb : 2 ≤ b) :
    (T+1)*(T+2)*ways (T+2) (b-2) = b*(b-1)*ways T b := by
  have h₁ := Nat.choose_succ_right_eq (T+b) T
  have h₂ := Nat.choose_succ_right_eq (T+b) (T+1)
  rw [show T+b-T=b by omega] at h₁
  rw [show T+b-(T+1)=b-1 by omega] at h₂
  rw [ways,ways,show T+2+(b-2)=T+b by omega]
  calc
    _ = (T+1)*((T+b).choose (T+2)*(T+2)) := by ring
    _ = (T+b).choose (T+1)*(T+1)*(b-1) := by rw [h₂]; ring
    _ = _ := by rw [h₁]; ring

def rising (T : ℕ) : ℕ → ℕ
  | 0 => 1
  | b+1 => rising T b*(T+b+1)

theorem clear_ways (T b : ℕ) : ways T b * b.factorial = rising T b := by
  induction b with
  | zero => simp [ways,rising]
  | succ b ih =>
    rw [Nat.factorial_succ,← Nat.mul_assoc,ways_step,rising,← ih]
    ring

theorem clear_mass {A B T b : ℕ}
    (h : A*b.factorial < B*((T+1)*(T+2)*rising T b)) : A < B*mass T b := by
  rw [← clear_ways,← Nat.mul_assoc _ (ways T b),← Nat.mul_assoc B] at h
  exact lt_of_not_ge fun he => h.not_ge (Nat.mul_le_mul_right _ he)

theorem gap {a b : ℕ} (d : ℕ) (hd : 0 < d) (he : a+d = b) : a < b := by omega

theorem cancel_right {a b d : ℕ} (h : a*d < b*d) : a < b :=
  lt_of_not_ge fun he => h.not_ge (Nat.mul_le_mul_right d he)

theorem cancel_le {a b d : ℕ} (hd : 0 < d) (h : a*d ≤ b*d) : a ≤ b := by
  by_contra! he
  exact h.not_gt (Nat.mul_lt_mul_of_pos_right he hd)

end Patterns.Weighted.Recovery
