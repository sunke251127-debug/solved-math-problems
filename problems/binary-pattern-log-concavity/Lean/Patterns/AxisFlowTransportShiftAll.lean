import Patterns.AxisFlowTransportShiftBudget

/-!
# Eliminating reverse interior pairs

All the remaining work in the pair criterion is on the
forward side when the edge allowance is available.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.shift_pay (F : PairFrame p k s r w i j)
    (hp : 5 ≤ p) (ha : 0 ≤ A) (hb : 0 ≤ B) (he : 15 ≤ A*(p:ℝ)^2)
    (hr : 2*i ≤ r) (hl : (rawSlice p s n r i a).reverse (rawSlice p s n w j a)) :
    ScoreSlice.Pays k i j A B (rawSlice p s n r i a) (rawSlice p s n w j a) := by
  have hi := F.ranges.2.2.2.2
  have hh := F.left
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (F.reverse_range hl).2.1
  have ht' : n=sliceStart p s r i a+(t+2) := by omega
  exact ScoreSlice.of_excess (F.raw a n).2 (F.shift_excess hp hr hl ht')
    (budget_allows (by omega) hi hr ht'
      (shift_budget hp F.score F.free ha hb he (by omega) _))

theorem PairFrame.shift_of_forward (F : PairFrame p k s r w i j) (n a : ℕ)
    (hp : 5 ≤ p) (ha : 0 ≤ A) (hb : 0 ≤ B) (he : EdgeRate p A)
    (hf : ForwardCertificate p k s A B) :
    ScoreSlice.Pays k i j A B (rawSlice p s n r i a) (rawSlice p s n w j a) := by
  apply F.interior n a hp ha hb he
  · intro h hn _
    have hi := F.lt
    have hu := F.left_le
    have hh := (F.forward_range h).1
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
    exact F.forward_budget h ht (hf _ _ _ (by omega) (by omega) (by omega))
  intro h hi _
  exact F.shift_pay hp ha hb (he.shift hp ha) hi h

theorem all_off_of_forward (hp : 5 ≤ c.p) (hk : 4 ≤ c.k)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (he : EdgeRate c.p A)
    (hf : ForwardCertificate c.p c.k (orderAt c) A B) : OffHits c A B := by
  apply off_of_frame (by omega) (by omega)
  intro r w i j F
  exact F.shift_of_forward _ _ hp ha hb he hf

end Patterns.Weighted.AxisFlow
