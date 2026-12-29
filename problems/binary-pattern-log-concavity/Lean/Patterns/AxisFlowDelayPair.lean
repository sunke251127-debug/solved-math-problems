import Patterns.AxisFlowDelayFrame

/-!
# Only the interior forward case remains from width seven

Both support boundaries and all reverse products
are now bounded at the price used in the hit inequality.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

def Ahead (p : ℕ) : Prop :=
  ∀ k s r w i j n a t, PairFrame p k s r w i j →
    (raisedRaw p s n r i a).forward (raisedRaw p s n w j a) →
    n=sliceStart p s r i a+t →
    ScoreSlice.Pays k i j (charge k j) 0 (raisedRaw p s n r i a) (raisedRaw p s n w j a)

theorem paired (hp : 7 ≤ p) (ha : Ahead p) (F : PairFrame p k s r w i j) (n a : ℕ) :
    ScoreSlice.Pays k i j (charge k j) 0 (raisedRaw p s n r i a) (raisedRaw p s n w j a) := by
  obtain ⟨hs,ht⟩ := F.raw a n
  apply F.raised_pay _ _ (charge_pos k j).le le_rfl
  · intro hl hn
    obtain ⟨t,h⟩ := Nat.exists_eq_add_of_le hn
    exact ha _ _ _ _ _ _ _ _ _ F hl h
  · exact fun h he => SlotDelay.reverse F hp he h
  · exact fun h hn => raise_price hs ht (Trio.forward_edge F hp h hn)
  exact fun h he => raise_price hs ht (SlotDelay.boundary F hp h he)

theorem eight_ahead (hp : 8 ≤ p) (hu : p ≤ 9) : Ahead p := by
  intro k s r w i j n a t F hl hn
  obtain ⟨hs,ht⟩ := F.raised a n
  exact raise_price hs ht (EightNine.forward F hp hu hl hn)

theorem from_ahead (hp : 7 ≤ c.p) (ha : Ahead c.p) (hk : 4 ≤ c.k) :
    Balanced c := by
  apply of_frame (by omega) hk
  intro r w i j F
  exact paired hp ha F _ _

end SlotDelay

end Patterns.Weighted.AxisFlow
