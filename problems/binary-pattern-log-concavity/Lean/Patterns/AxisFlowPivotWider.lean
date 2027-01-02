import Patterns.AxisFlowPivotExactReverse
import Patterns.AxisFlowPivotCertificates

/-!
# A uniform affine gap estimate from width eighteen

Pay the two interior comparisons with the sharper estimates.
The two zero-entry cases still use the edge inequalities. This
gives an affine lower bound with a positive constant term.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.wide_reverse (F : PairFrame p k s r w i j) (hp : 18 ≤ p)
    (hr : 2*i ≤ r) (hl : (raisedRaw p s n r i a).reverse (raisedRaw p s n w j a))
    (ht : n=sliceStart p s r i a+(t+2)) :
    ScoreSlice.Pays k i j (1/3) 0 (raisedRaw p s n r i a) (raisedRaw p s n w j a) := by
  obtain ⟨hp',_,_,_,hi⟩ := F.ranges
  have h₁ := F.left
  have h₂ := F.left_le
  have hx := WideMoment.reverse_budget hp F.score F.free F.free_le
    (by omega : r-2*i+1 ≤ k) (by omega : k+1+(r-2*i) ≤ 2*(r-i+1)) (t+2)
  exact ScoreSlice.of_excess (F.raised a n).2 (F.raised_reverse_excess hr hl ht)
    (exact_raised_allowance hp' hi hr ht hx)

theorem lift_eighteen (hp : 18 ≤ c.p) (hk : 4 ≤ c.k) : LiftPairs c (1/3) 0 := by
  have hp' : 18 ≤ (c.p:ℝ) := by exact_mod_cast hp
  have ha : 0 ≤ (1:ℝ)/3 := by norm_num
  have he : EdgeRate c.p (1/3) := by
    right
    linarith only [hp',sq_nonneg ((c.p:ℝ)-18)]
  apply lift_of_frame (by omega) hk
  intro r w i j F
  apply F.raised_pay _ _ ha le_rfl
  · intro h hn
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
    exact F.wide_forward hp h ht
  · intro h hi
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (F.raised_reverse_range h).2.1
    exact F.wide_reverse hp hi h (by omega :
      c.n=sliceStart c.p (orderAt c) r i (offset c)+(t+2))
  · exact fun h hn => F.forward_edge (by omega) ha he h hn
  exact fun h hi => F.reverse_edge (he.reverse F.width ha) h hi

theorem eighteen_gap (hp : 18 ≤ c.p) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    ((c.k:ℝ)+1)/((orderAt c:ℝ)+1)-z/3 ≤ c.gap z := by
  linarith only [(lift_eighteen hp hk).gap (by norm_num) le_rfl hz hi]

end Patterns.Weighted.AxisFlow
