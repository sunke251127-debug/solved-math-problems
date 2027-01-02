import Patterns.AxisFlowHighOrder

/-!
# Displacement in the high-weight range

The Pascal identity expresses the loss per
translated site in terms of the variance. Keeping
the load as a factor matters at arbitrary length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRange.place (_H : HighRange p n r s) (hi : i ≤ r) (ha : a ≤ p) :
    HighPlace p r i a :=
  (high_origin p (Nat.succ_le_succ hi)).step (by rw [zero_add]; exact ha)

theorem HighRange.pos (H : HighRange p n r s) (m : Model Z) (hi : i ≤ r) (ha : a ≤ p) :
    0 < tier m p n i a s := H.row_pos m (H.place hi ha) (Nat.le_succ _)

theorem HighRow.shift_one (H : HighRow m p n r s) (hi : i ≤ r) (ha : a+1 ≤ p) :
    1-loadFactor p n s/10000000 ≤
      freeMean (tier m p n i a) s - freeMean (tier m p n i (a+1)) s := by
  have hs := H.order
  obtain ⟨s,rfl⟩ : ∃ j, s=j+1 := ⟨s-1,by omega⟩
  have hb := H.place hi ha
  have hf := H.pos m hi (by omega : a ≤ p)
  have hg := H.row_pos m hb (by omega : s ≤ s+1+1)
  have hg' := H.pos m hi ha
  have hn := (hb.room H.toHighRange).le
  apply high_defect H.toHighRange (H.free m hb (Nat.le_succ s))
    (H.scaled_variance hb (Nat.le_succ s))
  rw [Nat.cast_succ]
  exact pascal_defect hf hg hg' (tier_pascal m p n i a s hn) (tier_pascal m p n i a (s+1) hn)

theorem HighRow.shift (H : HighRow m p n r s) (hi : i ≤ r) (hd : d ≤ p) :
    (1-loadFactor p n s/10000000)*d ≤
      freeMean (tier m p n i 0) s - freeMean (tier m p n i d) s ∧
    freeMean (tier m p n i 0) s - freeMean (tier m p n i d) s ≤ d := by
  constructor
  · induction d with
    | zero => simp
    | succ d ih =>
      have ht := H.shift_one hi hd
      rw [Nat.cast_succ]
      linarith only [ht,ih (by omega)]
  have ha := H.place hi (by omega : 0+d ≤ p)
  have hh := (offset_bounds m H.hp (by omega) ha.1 (ha.room H.toHighRange) H.upper).2
  rw [zero_add] at hh
  exact hh

end Patterns.Weighted.AxisFlow
