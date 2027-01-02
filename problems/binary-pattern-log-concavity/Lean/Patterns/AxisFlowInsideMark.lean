import Patterns.AxisFlowInsideOrder
import Patterns.AxisFlowChanges

/-!
# A marked boundary stays between two unmarked rows

Keep the same width, activity and initial offset.
All weights in the mixture are nonnegative at the
actual binomial order.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

theorem marked_tier (m : Model Z) (p i : ℕ) (ha : a ≤ n) :
    tier m p n (i+1) a = tier (bare m) p n (i+1) a + m.boundary • tier (bare m) p n i a := by
  rw [shifted_tier m p _ ha,shifted_tier (bare m) p (i+1) ha,shifted_tier (bare m) p i ha]
  funext s
  simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,tier,plain,Nat.succ_ne_zero,
    if_false,Nat.add_sub_cancel] using row_decomp m p (n-a) s (i+1)

theorem Inside.mass_pos (h : Inside p n i a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 256 ≤ s) (hi : i ≤ s+4) :
    0 < tier m p n i a s ∧ 0 < tier m p n i a (s+1) := by
  have hh := h.positive (bare m) rfl hp hs hi
  cases i with
  | zero => exact hh
  | succ i =>
    have ht := (h.fewer (Nat.le_succ i)).positive (bare m) rfl hp hs (by omega)
    rw [marked_tier m p i h.le]
    exact ⟨add_pos_of_pos_of_nonneg hh.1 (mul_nonneg m.hb ht.1.le),
      add_pos_of_pos_of_nonneg hh.2 (mul_nonneg m.hb ht.2.le)⟩

theorem mix_span {f g : ℕ → ℝ} (hf : 0 < f s) (hg : 0 < g s) (hz : 0 ≤ z)
    (he : freeMean f s ≤ freeMean g s) :
    freeMean f s ≤ freeMean (f+z • g) s ∧ freeMean (f+z • g) s ≤ freeMean g s := by
  have hh : 0 < (f+z • g) s := add_pos_of_pos_of_nonneg hf (mul_nonneg hz hg.le)
  have hw : 0 ≤ f s/(f+z • g) s := (div_pos hf hh).le
  have hu : f s/(f+z • g) s ≤ 1 := by
    rw [div_le_iff₀ hh,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg hz hg.le)
  rw [mixed_mean (x:=z) hf hg hh rfl rfl]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left he hw,
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu)]

theorem Inside.marked_span (h : Inside p n (i+2) a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 256 ≤ s) (hi : i+1 ≤ s+4) :
    atOrder (bare m) p n s (i+1) a ≤ atOrder m p n s (i+1) a ∧
    atOrder m p n s (i+1) a ≤ atOrder (bare m) p n s i a := by
  have hf := ((h.fewer (by omega : i+1 ≤ i+2)).positive (bare m) rfl hp hs hi).2
  have hg := ((h.fewer (by omega : i ≤ i+2)).positive (bare m) rfl hp hs (by omega)).2
  have ht := (middle_order (bare m) rfl hp hs hi).1 a h
  unfold atOrder
  rw [marked_tier m p i h.le]
  exact mix_span hf hg m.hb ht

theorem Inside.order (h : Inside p n (i+2) a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 256 ≤ s) (hi : i+1 ≤ s+4) :
    atOrder m p n s (i+1) a ≤ atOrder m p n s i a := by
  apply (h.marked_span m hp hs hi).2.trans
  cases i with
  | zero => exact le_rfl
  | succ i =>
    exact ((h.fewer (by omega : i+2 ≤ i+1+2)).marked_span m hp hs (by omega)).1

end Patterns.Weighted.AxisFlow
