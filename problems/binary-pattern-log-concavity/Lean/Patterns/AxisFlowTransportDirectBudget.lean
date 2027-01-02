import Patterns.AxisFlowTransportDirectExcess

/-!
# Flexible forward budgets

For each length and index difference one can choose either cost
test. Keep the number of extra hits available in both tests.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem PairFrame.direct_excess (F : PairFrame p k s r w i j) (hp : 5 ≤ p)
    (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a))
    (ht : n=sliceStart p s r i a+t)
    (he : DirectCost p s (r-2*i) t (i-j) x) :
    let S := rawSlice p s n r i a
    let T := rawSlice p s n w j a
    S.excess T ≤ (((i:ℝ)-j)^2*x)*(S.mid*T.mid) := by
  obtain ⟨hr,_,_,hh⟩ := F.forward_range hl
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hh
  have hv' : n=sliceStart p s w j a+(v+2) := by omega
  obtain ⟨h1,h2,_⟩ := F.direct_range hp ht hv'
  have hm := F.direct_middle hl ht
  dsimp only
  rw [← Nat.cast_sub F.lt.le]
  rcases he with h|h
  · exact (F.direct_distortion hp hl ht hv').trans
      (mul_le_mul_of_nonneg_right (direct_scalar (by omega) h1 h2 h) hm.le)
  obtain ⟨hS,hT⟩ := F.raw a n
  exact hS.subtract_middle hT hm hl (F.direct_transfer hr ht hv'
    (direct_rate_compare (by omega) F.ranges.2.1 (by omega) _
      (direct_delay_bound (by omega) h2) h))

def DirectCertificate (p k s : ℕ) (A B : ℝ) : Prop :=
  ∀ q i t d : ℕ, 1 ≤ q → q+2*i ≤ k+1 → k ≤ q+2*i+1 → 1 ≤ d → d ≤ i →
    ∃ x : ℝ, DirectCost p s q t d x ∧ ScoreBudget p k s q (q+i) t A B x

theorem PairFrame.direct_pay (F : PairFrame p k s r w i j)
    (hp : 5 ≤ p) (hl : (rawSlice p s n r i a).forward (rawSlice p s n w j a))
    (ht : n=sliceStart p s r i a+t) (hf : DirectCertificate p k s A B) :
    ScoreSlice.Pays k i j A B (rawSlice p s n r i a) (rawSlice p s n w j a) := by
  have hi := F.lt
  have hr := (F.forward_range hl).1
  have hu := F.left_le
  have hh := F.left
  obtain ⟨x,hx,he⟩ := hf (r-2*i) i t (i-j) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show r-2*i+i=r-i by omega] at he
  exact ScoreSlice.of_excess (F.raw a n).2 (F.direct_excess hp hl ht hx)
    (budget_allows (by omega) (by omega) (by omega) ht he)

end Patterns.Weighted.AxisFlow
