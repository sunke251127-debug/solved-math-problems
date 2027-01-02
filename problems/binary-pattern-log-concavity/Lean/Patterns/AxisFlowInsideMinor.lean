import Patterns.AxisFlowInsideMark

/-!
# All boundary weights in the middle length range

The lower order mean comparison controls one
adjacent offset minor. Positivity carries the
inequality over any number of consecutive offsets.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

theorem Inside.unit (h : Inside p n (i+2) (a+1) s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 258 ≤ s) (hi : i+1 ≤ s+2) :
    tier m p n i a s*tier m p n (i+1) (a+1) s ≤
    tier m p n (i+1) a s*tier m p n i (a+1) s := by
  obtain ⟨s,rfl⟩ : ∃ j, s=j+1+1 := ⟨s-2,by omega⟩
  have ht := h.lower (by omega : s ≤ s+1+1)
  have hf := ((ht.fewer (by omega : i+1 ≤ i+2)).mass_pos m hp (by omega) (by omega)).2
  have hg := ((ht.fewer (by omega : i ≤ i+2)).mass_pos m hp (by omega) (by omega)).2
  have hh := ht.order m hp (by omega) (by omega)
  unfold atOrder at hh
  rw [freeMean,freeMean,div_le_div_iff₀ hf hg,firstMoment,firstMoment] at hh
  rw [tier_pascal m p n i a (s+1) h.le,tier_pascal m p n (i+1) a (s+1) h.le]
  apply le_of_mul_le_mul_left _ (show 0 < ((s+1:ℕ):ℝ)+1 by positivity)
  linarith only [hh]

theorem Inside.minor (h : Inside p n (i+2) b s) (hab : a ≤ b)
    (m : Model Z) (hp : 55 ≤ p) (hs : 258 ≤ s) (hi : i+1 ≤ s+2) :
    tier m p n i a s*tier m p n (i+1) b s ≤
    tier m p n (i+1) a s*tier m p n i b s := by
  have ht {x : ℕ} (hx : Inside p n (i+2) x s) : 0 < tier m p n i x s :=
    ((hx.fewer (by omega : i ≤ i+2)).mass_pos m hp (by omega) (by omega)).1
  suffices tier m p n (i+1) b s/tier m p n i b s ≤
      tier m p n (i+1) a s/tier m p n i a s by
    rw [div_le_div_iff₀ (ht h) (ht (h.earlier hab)),mul_comm] at this
    exact this
  induction b,hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have hb := h.earlier (Nat.le_succ b)
    apply le_trans _ (ih hb)
    rw [div_le_div_iff₀ (ht h) (ht hb),mul_comm]
    exact h.unit m hp hs hi

theorem Inside.walk_left (h : Inside p n (i+4) a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 258 ≤ s) (hi : i+1 ≤ s+2) :
    tier m p n i a s*walk m p n (i+1) a s ≤
    tier m p n (i+1) a s*walk m p n i a s := by
  rw [walk,walk,mul_sum,mul_sum]
  apply sum_le_sum
  intro t ht
  have := mem_range.mp ht
  exact (h.shift (by omega : a+t+1 ≤ a+p)).minor (by omega) m hp hs hi

theorem Inside.walk_right (h : Inside p n (i+4) a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 258 ≤ s) (hi : i+1 ≤ s+2) :
    walk m p n i a s*tier m p n (i+1) (a+p) s ≤
    walk m p n (i+1) a s*tier m p n i (a+p) s := by
  rw [walk,walk,sum_mul,sum_mul]
  apply sum_le_sum
  intro t ht
  have := mem_range.mp ht
  exact h.pair.minor (by omega : a+t+1 ≤ a+p) m hp hs hi

end Patterns.Weighted.AxisFlow
