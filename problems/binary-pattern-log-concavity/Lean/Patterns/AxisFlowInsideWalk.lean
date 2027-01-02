import Patterns.AxisFlowInside
import Patterns.AxisFlowMinorSums

/-!
# The ordinary increment in the middle range

Every single consumes between one and p units.
Use the lower and upper translations at the
same order, then sum without dividing the walk.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

def atOrder (m : Model Z) (p n s i a : ℕ) :=
  freeMean (tier m p n i a) (s+1)

theorem Inside.moves (h : Inside p n i b s) (hab : a ≤ b)
    (m : Model Z) (hb : m.boundary=0) (hp : 55 ≤ p) (hs : 256 ≤ s) (hi : i ≤ s+4) :
    atOrder m p n s i b ≤ atOrder m p n s i a := by
  have ht : (a:ℝ) ≤ b := by exact_mod_cast hab
  unfold atOrder
  linarith only [ht,(h.translate hab m hb hp hs hi).1]

theorem Inside.walk_span (h : Inside p n (i+2) a s)
    (m : Model Z) (hb : m.boundary=0) (hp : 55 ≤ p) (hs : 256 ≤ s) (hi : i ≤ s+4) :
    atOrder m p n s i (a+p)*walk m p n i a (s+1) ≤
      firstMoment (walk m p n i a) (s+1) ∧
    firstMoment (walk m p n i a) (s+1) ≤
      atOrder m p n s i a*walk m p n i a (s+1) := by
  have hh (j : ℕ) (hj : j ∈ range p) :
      atOrder m p n s i (a+p)*tier m p n i (a+j+1) (s+1) ≤
        firstMoment (tier m p n i (a+j+1)) (s+1) ∧
      firstMoment (tier m p n i (a+j+1)) (s+1) ≤
        atOrder m p n s i a*tier m p n i (a+j+1) (s+1) := by
    have := mem_range.mp hj
    have ht : a+j+1 ≤ a+p := by omega
    have hf := h.shift ht
    have hv := (hf.positive m hb hp hs hi).2
    rw [← mean_mul hv]
    exact ⟨mul_le_mul_of_nonneg_right (h.pair.moves ht m hb hp hs hi) hv.le,
      mul_le_mul_of_nonneg_right (hf.moves (by omega) m hb hp hs hi) hv.le⟩
  have hl := sum_le_sum (fun j hj => (hh j hj).1)
  have hu := sum_le_sum (fun j hj => (hh j hj).2)
  simpa only [firstMoment,walk,← mul_sum] using And.intro hl hu

theorem Inside.first (h : Inside p n 2 a s)
    (m : Model Z) (hb : m.boundary=0) (hp : 55 ≤ p) (hs : 256 ≤ s) :
    atOrder m p n s 0 (a+p) ≤ atOrder m p n s 1 a ∧
    atOrder m p n s 1 a ≤ atOrder m p n s 0 a := by
  have ht := h.walk_span m hb hp hs (Nat.zero_le _)
  have he : walk m p n 0 a = tier m p n 1 a := by
    funext j
    rw [expand_one,hb,zero_mul,add_zero]
  rw [he] at ht
  have hv := ((h.fewer (by decide : 1 ≤ 2)).positive m hb hp hs (by omega)).2
  rw [← mean_mul hv] at ht
  exact ⟨le_of_mul_le_mul_right ht.1 hv,le_of_mul_le_mul_right ht.2 hv⟩

end Patterns.Weighted.AxisFlow
