import Patterns.AxisFlowCentralMark

/-!
# Uniform control at a variable initial offset

At the lower order the two pure means differ by
at most the width. This follows by applying the
interlacing estimate at one order lower.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {P S L T H V B q M t u v w x y z : ℝ} {f g : ℕ → ℝ} {F : OffsetSum}

theorem Inside.bare_distance (h : Inside p n (i+3) a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 276 ≤ s) (hi : i+1 ≤ s+3) :
    |freeMean (tier (bare m) p n (i+1) a) s - freeMean (tier (bare m) p n i a) s| ≤ p := by
  obtain ⟨s,rfl⟩ : ∃ j, s=j+1 := ⟨s-1,by omega⟩
  have ht := h.lower (Nat.le_succ s)
  obtain ⟨hl,hu⟩ := middle_order (bare m) rfl hp (by omega : 256 ≤ s) (by omega : i+1 ≤ s+4)
  have hf := hl a (ht.fewer (by omega))
  have hg := hu a ht
  have he := ((ht.fewer (by omega : i+2 ≤ i+3)).pair.translate
    (Nat.le_add_right a p) (bare m) rfl hp (by omega) (by omega)).2
  rw [Nat.cast_add] at he
  unfold atOrder at hf hg
  rw [abs_le]
  constructor <;> linarith only [hf,hg,he,Nat.cast_nonneg (α:=ℝ) p]

theorem Inside.full (h : Inside p n (i+2) a s)
    (m : Model Z) (hp : 55 ≤ p) (hs : 276 ≤ s) (hi : i ≤ s+3) :
    FullBounds p s (tier m p n i a) := by
  have ht := h.fewer (by omega : i ≤ i+2)
  have hf := ht.pure (bare m) rfl hp hs (by omega)
  cases i with
  | zero => exact pure_to_full hp hs hf
  | succ i =>
    have hu := ht.fewer (Nat.le_succ i)
    have hg := hu.pure (bare m) rfl hp hs (by omega)
    have h₁ := ht.positive (bare m) rfl hp (by omega) (by omega)
    have h₂ := hu.positive (bare m) rfl hp (by omega) (by omega)
    rw [marked_tier m p i h.le]
    exact full_mixture hp hs h₁.1 h₁.2 h₂.1 h₂.2 m.hb
      (h.bare_distance m hp hs hi) hf hg

end Patterns.Weighted.AxisFlow
