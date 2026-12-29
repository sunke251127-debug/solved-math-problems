import Patterns.AxisFlowPivotCut

/-!
# Support conditions for scaled pairs

Positive scaling does not move a support boundary. In the
interior the two same-side products can still be divided.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.raised (F : PairFrame p k s r w i j) (a n : ℕ) :
    (raisedRaw p s n r i a).Sound ∧ (raisedRaw p s n w j a).Sound := by
  obtain ⟨hp,hs,hr,hw,_⟩ := F.ranges
  have h₁ := F.left_le
  have h₂ := F.right_le
  have h₃ := F.free
  exact ⟨raised_sound (by omega) hs hr (by omega) _ _ _,
    raised_sound (by omega) hs hw (by omega) _ _ _⟩

theorem raised_lower (hp : 2 ≤ p) (hs : 1 ≤ s) (hr : 1 ≤ r) :
    0 < (raisedRaw p s n r i a).lo ↔ 2*i+1 ≤ r ∧ sliceStart p s r i a ≤ n+2 := by
  change 0 < scoreLift s*(rawSlice p s n r i a).lo ↔ _
  rw [mul_pos_iff_of_pos_left (score_lift_pos hs)]
  exact raw_lower hp hs hr

theorem raised_upper (hp : 2 ≤ p) :
    0 < (raisedRaw p s n r i a).hi ↔ 2*i ≤ r+1 ∧ sliceStart p s r i a+2 ≤ n :=
  raw_upper hp

theorem raised_mid (hp : 2 ≤ p) :
    0 < (raisedRaw p s n r i a).mid ↔ 2*i ≤ r ∧ sliceStart p s r i a ≤ n :=
  raw_mid hp

end Patterns.Weighted.AxisFlow
