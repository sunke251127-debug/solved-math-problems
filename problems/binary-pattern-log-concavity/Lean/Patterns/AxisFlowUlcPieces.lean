import Patterns.AxisFlowUlcBoundary

/-!
# A local comparison at fixed support offsets

The same criterion treats both boundaries. This theorem takes only
the central q and m as inputs, so the support substitution can be
carried out separately.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem piece_cost (hp : 2 ≤ p) (hb : b ≤ 1) (hs : 3 ≤ s)
    (hq : 2 ≤ q) (hu : q+1 ≤ s) (hm : q+1 ≤ n) (t : ℕ) :
    ∃ x, hitCost q n x ∧
      hitPiece p b s (q+2) (n+1) (p-2+(p-2+t)) * hitPiece p b s (q-2) (n-1) t ≤
        x * hitPiece p b s q n (p-2+t)^2 := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · refine ⟨_,plain_cost hq hm hu,?_⟩
    have he := box_shift_bound hp hs (q-2) t (by omega)
    rw [show q-2+4 = q+2 by omega,Nat.sub_add_cancel hq] at he
    exact he
  rcases hq.eq_or_lt with he|he
  · subst q
    exact ⟨_,last_cost hm hs,piece_last hp hs hm t⟩
  exact ⟨_,marked_cost hq hm hu,piece_inside hp hs he hu hm t⟩

theorem piece_local (hp : 2 ≤ p) (hb : b ≤ 1) (hs : 3 ≤ s) (hi : 1 ≤ i)
    (hq : 2 ≤ q) (hu : q+1 ≤ s) (hm : n=q+i) (t : ℕ) :
    hitLocal i n
      (((n+1).choose (i-1):ℝ)*hitPiece p b s (q+2) (n+1) (p-2+(p-2+t)))
      ((n.choose i:ℝ)*hitPiece p b s q n (p-2+t))
      (((n-1).choose (i+1):ℝ)*hitPiece p b s (q-2) (n-1) t) := by
  obtain ⟨x,hc,he⟩ := piece_cost hp hb hs hq hu (by omega : q+1 ≤ n) t
  exact hit_combine hi hq hm hc he

end Patterns.Weighted.AxisFlow
