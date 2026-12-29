import Patterns.AxisFlowPivotReverse

/-!
# The original three tests imply the stronger gap bound

Use the scaled argument in the interior and the two homogeneous
bounds at the edge. The tests do not depend on the word length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.raised_certificates (F : PairFrame p k s r w i j) (n a : ℕ)
    (hp : 5 ≤ p) (ha : 0 ≤ A) (hb : 0 ≤ B) (he : EdgeRate p A)
    (hf : ForwardCertificate p k s A B) (hr : ReverseCertificate p k s A B) :
    ScoreSlice.Pays k i j A B (raisedRaw p s n r i a) (raisedRaw p s n w j a) := by
  have hi := F.lt
  have hl := F.left
  have hu := F.left_le
  apply F.raised_pay n a ha hb
  · intro h hn
    have hh := (F.raised_forward_range h).1
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
    exact F.raised_forward_budget ha h ht (hf _ _ _ (by omega) (by omega) (by omega))
  · intro h hi'
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (F.raised_reverse_range h).2.1
    exact F.raised_reverse_budget ha hi' h (by omega : n=sliceStart p s r i a+(t+2))
      (hr _ _ _ (by omega) (by omega))
  · exact fun h hn => F.forward_edge hp ha he h hn
  exact fun h hi' => F.reverse_edge (he.reverse F.width ha) h hi'

theorem lift_of_certificates (hp : 5 ≤ c.p) (hk : 4 ≤ c.k)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (he : EdgeRate c.p A)
    (hf : ForwardCertificate c.p c.k (orderAt c) A B)
    (hr : ReverseCertificate c.p c.k (orderAt c) A B) : LiftPairs c A B := by
  apply lift_of_frame (by omega) (by omega)
  intro r w i j F
  exact F.raised_certificates _ _ hp ha hb he hf hr

end Patterns.Weighted.AxisFlow
