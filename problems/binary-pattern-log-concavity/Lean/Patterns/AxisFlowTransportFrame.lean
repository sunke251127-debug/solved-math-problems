import Patterns.AxisFlowTransportMerge

/-!
# The range of parameters after cutting the first boundary

The two slot counts differ by at most one. When the common boundary
is zero the single unmarked comparison suffices. Otherwise bilinearity
combines four comparisons.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

structure PairFrame (p k s r w i j : ℕ) : Prop where
  width : 4 ≤ p
  score : 4 ≤ k
  free : k ≤ s
  free_le : s ≤ k+1
  left : k ≤ r+1
  left_le : r ≤ k+1
  right : k ≤ w+1
  right_le : w ≤ k+1
  near : r ≤ w+1
  near' : w ≤ r+1
  lt : j < i

theorem cut_frame (hp : 4 ≤ c.p) (hk : 4 ≤ c.k) (hij : j < i)
    (he : e ≤ boundary c) (hf : h ≤ boundary c) :
    PairFrame c.p c.k (orderAt c) (slotsAt c-e) (slotsAt c-h) i j := by
  obtain ⟨hl,hm,hu⟩ := slot_range c
  have hb : boundary c ≤ 1 := by unfold boundary; split <;> omega
  constructor <;> omega

theorem off_of_cut (hk : 2 ≤ c.k) (hh : ∀ i j, j < i → ∀ e h, e ≤ boundary c → h ≤ boundary c →
    ScoreSlice.Pays c.k i j A B (cutSlice c e i) (cutSlice c h j)) : OffHits c A B := by
  apply off_of_center
  intro i j hij
  rw [center_split hk,center_split hk]
  have h0 := hh i j hij 0 0 (Nat.zero_le _) (Nat.zero_le _)
  by_cases hb : boundary c=0
  · rw [hb,Nat.cast_zero]
    simpa only [ScoreSlice.merge,zero_mul,add_zero] using h0
  have h1 : 1 ≤ boundary c := by omega
  have h01 := hh i j hij 0 1 (Nat.zero_le _) h1
  have h10 := hh i j hij 1 0 h1 (Nat.zero_le _)
  have h11 := hh i j hij 1 1 h1 h1
  exact (h0.right h01 (Nat.cast_nonneg _)).left (h10.right h11 (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

theorem off_of_frame (hp : 4 ≤ c.p) (hk : 4 ≤ c.k)
    (hh : ∀ r w i j, PairFrame c.p c.k (orderAt c) r w i j →
      ScoreSlice.Pays c.k i j A B (rawSlice c.p (orderAt c) c.n r i (offset c))
        (rawSlice c.p (orderAt c) c.n w j (offset c))) : OffHits c A B := by
  apply off_of_cut (by omega)
  intro i j hij e f he hf
  exact hh _ _ _ _ (cut_frame hp hk hij he hf)

end Patterns.Weighted.AxisFlow
