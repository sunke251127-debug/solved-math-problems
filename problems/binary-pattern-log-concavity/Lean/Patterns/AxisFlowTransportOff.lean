import Patterns.AxisFlowTransportDiagonal

/-!
# Reduction to pairs with different hit counts

The equal-index contribution has the right sign at every width
and score. No bound on the word length or the weight is used in
removing it.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def OffHits (c : Center) (A B : ℝ) : Prop :=
  ∀ i j : ℕ, j < i →
    ((c.k:ℝ)+1)*hitMinor (hitCoeff c (c.k-1)) (hitCoeff c c.k) (hitCoeff c (c.k+1)) i j ≤
      A*(((i:ℝ)-j)^2/i*(hitCoeff c c.k (i-1)*hitCoeff c c.k j))+
      B/((c.k:ℝ)+1)*(((i:ℝ)-j)^2*(hitCoeff c c.k i*hitCoeff c c.k j))

theorem off_hits_iff (c : Center) (A B : ℝ) :
    OffHits c A B ↔ HitPairs c.k A B (hitCoeff c (c.k-1)) (hitCoeff c c.k)
      (hitCoeff c (c.k+1)) := by
  constructor
  · intro hh
    refine ⟨hit_diagonal c,?_⟩
    intro i j hij
    rw [hit_prior_at _ (by omega : 1 ≤ i)]
    exact hh i j hij
  intro hh i j hij
  have he := hh.pair i j hij
  rwa [hit_prior_at _ (by omega : 1 ≤ i)] at he

theorem OffHits.gap (h : OffHits c A B) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : -(A*z+B/4) ≤ c.gap z :=
  all_pair_gap ((off_hits_iff c A B).mp h) ha hb hz hi

theorem first_off_test (hz : 0 ≤ z)
    (ht : ∀ c : Center, 4 ≤ c.p → AxisBand.past c.p z → 4 ≤ c.k → c.k < 10^160 →
      c.three → 2*c.k+c.p ≤ c.n+4 → (LongWord c → z < 3*(c.p:ℝ)) →
        ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A*z+B/4 ≤ (4*z-2)/3 ∧ OffHits c A B) :
    z ∈ valid 1 1 := by
  apply first_pair_test hz
  intro c hp he hk hu hc hn hl
  obtain ⟨A,B,ha,hb,hw,hh⟩ := ht c hp he hk hu hc hn hl
  exact ⟨A,B,ha,hb,hw,(off_hits_iff c A B).mp hh⟩

end Patterns.Weighted.AxisFlow
