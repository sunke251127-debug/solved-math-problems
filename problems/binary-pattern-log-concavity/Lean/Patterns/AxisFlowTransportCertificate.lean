import Patterns.AxisFlowTransportReverseRatio

/-!
# Two scalar tests for all pairs of distinct hits

Neither test refers to the other column or the word length.
The index t measures the length still available in the first column.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def ForwardCertificate (p k s : ℕ) (A B : ℝ) : Prop :=
  ∀ q m t : ℕ, 1 ≤ q → q+1 ≤ k → q+1 ≤ m →
    ScoreBudget p k s q m t A B (forwardCost p t)

def ReverseCertificate (p k s : ℕ) (A B : ℝ) : Prop :=
  ∀ q m t : ℕ, q+1 ≤ k → k+1 ≤ 2*(m+1) →
    ScoreBudget p k s q m (t+2) A B (reverseCost k q)

theorem PairFrame.of_certificates (F : PairFrame p k s r w i j) (n a : ℕ)
    (hp : 5 ≤ p) (hk : 11 ≤ k) (ha : 0 ≤ A) (hb : 0 ≤ B) (he : EdgeRate p A)
    (hf : ForwardCertificate p k s A B) (hr : ReverseCertificate p k s A B) :
    ScoreSlice.Pays k i j A B (rawSlice p s n r i a) (rawSlice p s n w j a) := by
  have hi := F.lt
  have hl := F.left
  have hu := F.left_le
  apply F.interior n a hp ha hb he
  · intro h hn _
    have hh := (F.forward_range h).1
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
    exact F.forward_budget h ht (hf _ _ _ (by omega) (by omega) (by omega))
  intro h hi' _
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (F.reverse_range h).2.1
  exact F.reverse_budget hk hi' h (by omega : n=sliceStart p s r i a+(t+2))
    (hr _ _ _ (by omega) (by omega))

theorem off_of_certificates (hp : 5 ≤ c.p) (hk : 11 ≤ c.k)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (he : EdgeRate c.p A)
    (hf : ForwardCertificate c.p c.k (orderAt c) A B)
    (hr : ReverseCertificate c.p c.k (orderAt c) A B) : OffHits c A B := by
  apply off_of_frame (by omega) (by omega)
  intro r w i j F
  exact F.of_certificates _ _ hp hk ha hb he hf hr

end Patterns.Weighted.AxisFlow
