import Patterns.AxisFlowPivotSlice

/-!
# Recombining the scaled off-diagonal pairs

The condition on the two split rows is bilinear in the first
edge. After recombination the earlier diagonal estimate supplies
the only missing part of the full comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem lift_of_center (hh : ∀ i j, j < i →
    ScoreSlice.Pays c.k i j A B (raisedCenter c i) (raisedCenter c j)) : LiftPairs c A B := by
  refine ⟨lift_diagonal c,?_⟩
  intro i j hij
  have he := (ScoreSlice.pays_iff (by omega : 1 ≤ i)).mp (hh i j hij)
  rw [hit_prior_at _ (by omega : 1 ≤ i)]
  simp only [raisedCenter,ScoreSlice.raised,centerSlice,ScoreSlice.excess] at he
  unfold hitMinor liftLeft
  convert he using 1 <;> ring

theorem lift_of_cut (hk : 2 ≤ c.k) (hh : ∀ i j, j < i → ∀ e h, e ≤ boundary c → h ≤ boundary c →
    ScoreSlice.Pays c.k i j A B (raisedCut c e i) (raisedCut c h j)) : LiftPairs c A B := by
  apply lift_of_center
  intro i j hij
  rw [raised_split hk,raised_split hk]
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

theorem lift_of_frame (hp : 4 ≤ c.p) (hk : 4 ≤ c.k)
    (hh : ∀ r w i j, PairFrame c.p c.k (orderAt c) r w i j →
      ScoreSlice.Pays c.k i j A B (raisedRaw c.p (orderAt c) c.n r i (offset c))
        (raisedRaw c.p (orderAt c) c.n w j (offset c))) : LiftPairs c A B := by
  apply lift_of_cut (by omega)
  intro i j hij e f he hf
  exact hh _ _ _ _ (cut_frame hp hk hij he hf)

end Patterns.Weighted.AxisFlow
