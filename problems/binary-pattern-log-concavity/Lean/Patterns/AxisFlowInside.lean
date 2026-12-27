import Patterns.AxisFlowGeoRange

/-!
# The half-width reserve at a variable offset

Adding a full width to the initial offset corresponds
to removing exactly two slots. This will allow the
two opposite bounds on a mean to propagate together.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

def Inside (p n i a s : ℕ) := 200*a+100*i*p+47*s*p ≤ 200*n

theorem Inside.le (h : Inside p n i a s) : a ≤ n := by
  unfold Inside at h
  omega

theorem Inside.middle (h : Inside p n i a s) : Middle p (n-a) i s := by
  unfold Inside at h
  unfold Middle
  omega

theorem Inside.fewer (h : Inside p n i a s) (hi : j ≤ i) : Inside p n j a s := by
  have := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 100 hi)
  unfold Inside at *
  omega

theorem Inside.earlier (h : Inside p n i a s) (ha : b ≤ a) : Inside p n i b s := by
  unfold Inside at *
  omega

theorem Inside.lower (h : Inside p n i a s) (ht : k ≤ s) : Inside p n i a k := by
  have := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 47 ht)
  unfold Inside at *
  omega

theorem Inside.pair (h : Inside p n (i+2) a s) : Inside p n i (a+p) s := by
  unfold Inside at *
  rwa [show 200*(a+p)+100*i*p=200*a+100*(i+2)*p by ring]

theorem Inside.shift (h : Inside p n (i+2) a s) (hd : b ≤ a+p) :
    Inside p n i b s := h.pair.earlier hd

theorem shifted_tier (m : Model Z) (p i : ℕ) (ha : a ≤ n) :
    tier m p n i a = tier m p (n-a) i 0 := by
  funext s
  unfold tier
  rw [row_shift,if_pos ha]

theorem Inside.positive (h : Inside p n i a s)
    (m : Model Z) (hb : m.boundary=0) (hp : 55 ≤ p) (hs : 256 ≤ s) (hi : i ≤ s+4) :
    0 < tier m p n i a s ∧ 0 < tier m p n i a (s+1) := by
  rw [shifted_tier m p i h.le]
  exact h.middle.positive m hb hp hs hi

theorem Inside.step (h : Inside p n i (a+1) s)
    (m : Model Z) (hb : m.boundary=0) (hp : 55 ≤ p) (hs : 256 ≤ s) (hi : i ≤ s+4) :
    3/8 ≤ freeMean (tier m p n i a) (s+1) - freeMean (tier m p n i (a+1)) (s+1) ∧
    freeMean (tier m p n i a) (s+1) - freeMean (tier m p n i (a+1)) (s+1) ≤ 1 := by
  have ha := h.le
  rw [shifted_tier m p i (by omega : a ≤ n),shifted_tier m p i ha,
    show n-a=n-(a+1)+1 by omega]
  exact (h.middle.tests m hb hp hs hi).rise

theorem Inside.translate (h : Inside p n i b s) (hab : a ≤ b)
    (m : Model Z) (hb : m.boundary=0) (hp : 55 ≤ p) (hs : 256 ≤ s) (hi : i ≤ s+4) :
    3/8*((b:ℝ)-a) ≤ freeMean (tier m p n i a) (s+1) - freeMean (tier m p n i b) (s+1) ∧
    freeMean (tier m p n i a) (s+1) - freeMean (tier m p n i b) (s+1) ≤ (b:ℝ)-a := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    obtain ⟨hl,hu⟩ := h.step m hb hp hs hi
    obtain ⟨hl',hu'⟩ := ih (h.earlier (Nat.le_succ _))
    rw [Nat.cast_succ]
    constructor <;> linarith only [hl,hu,hl',hu']

end Patterns.Weighted.AxisFlow
