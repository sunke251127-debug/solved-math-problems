import Patterns.AxisFlowMixing

/-!
# Length reserve for binomial rows

The reserve is shared by all descendants, including
the jump by two slots. This makes it possible to use
the same lower bound for every conditional mean.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p R n i a b s d : ℕ}

def Room (p R n i a : ℕ) : Prop := a+(i+2*R)*p ≤ n

theorem Room.earlier (h : Room p R n i a) (he : b ≤ a) : Room p R n i b :=
  le_trans (Nat.add_le_add_right he _) h

theorem Room.fewer (h : Room p R n i a) {j : ℕ} (he : j ≤ i) : Room p R n j a :=
  le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right he _)) _) h

theorem Room.step (h : Room p R n (i+1) a) (he : b ≤ a+p) : Room p R n i b := by
  unfold Room at *
  rw [show i+1+2*R = (i+2*R)+1 by omega, Nat.add_mul, one_mul] at h
  omega

theorem Room.le (h : Room p R n i a) : a ≤ n := le_trans (Nat.le_add_right _ _) h

theorem Room.reserve (h : Room p R n i a) (hp : 1 ≤ p) :
    2*R ≤ n-a := by
  have hl := Nat.mul_le_mul_left (i+2*R) hp
  rw [Nat.mul_one] at hl
  unfold Room at h
  omega

def tier (m : Model Z) (p n i a : ℕ) (s : ℕ) := row m p s n i a

theorem tier_zero (m : Model Z) (p n a s : ℕ) (h : a ≤ n) :
    tier m p n 0 a s = ((n-a).choose s:ℝ) := by
  simp only [tier,row,shifted,if_pos h]

theorem tier_one (m : Model Z) (p n a : ℕ) :
    tier m p n 1 a =
    (∑ t ∈ range p, tier m p n 0 (a+t+1)) + m.boundary • tier m p n 0 a := by
  funext s
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_apply,tier,row]

theorem tier_two (m : Model Z) (p n i a : ℕ) :
    tier m p n (i+2) a =
    (∑ t ∈ range p, tier m p n (i+1) (a+t+1)) + m.z • tier m p n i (a+p) := by
  funext s
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_apply,tier]
  rw [row]

theorem tier_pascal (m : Model Z) (p n i a s : ℕ) (ha : a+1 ≤ n) :
    tier m p n i a (s+1) = tier m p n i (a+1) (s+1) + tier m p n i (a+1) s := by
  unfold tier
  rw [row_shift m p _ n i a, if_pos (by omega : a ≤ n),
    row_shift m p _ n i (a+1), if_pos ha,
    row_shift m p s n i (a+1), if_pos ha,
    show n-a = n-(a+1)+1 by omega, row_pascal]

end Patterns.Weighted.AxisFlow
