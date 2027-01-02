import Patterns.AxisFlowGeoSolution
import Patterns.AxisFlowTiltLength

/-!
# An unconditional length comparison with a half-width reserve

The geometric radius is now eliminated. A slot costs
only p/2 in the length condition. The remaining
47ps/200 depends on the binomial order.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density

variable {Z : ℝ} {m : Model Z} {p i j s a n k : ℕ} {q t d u v x y z l w M : ℝ} {F G E H V W : ℝ → ℝ}

def Middle (p n i s : ℕ) := 100*i*p+47*s*p ≤ 200*n

theorem Middle.fewer (h : Middle p n i s) (hj : j ≤ i) : Middle p n j s := by
  unfold Middle at *
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 100 hj)) _).trans h

theorem Middle.more (h : Middle p n i s) (hn : n ≤ a) : Middle p a i s :=
  le_trans h (Nat.mul_le_mul_left 200 hn)

theorem Middle.real (h : Middle p n i s) : i*(p:ℝ)/2 + 47/200*p*s ≤ (n:ℝ)+1/2 := by
  unfold Middle at h
  have hh : 100*(i:ℝ)*p+47*(s:ℝ)*p ≤ 200*n := by exact_mod_cast h
  linarith only [hh]

theorem Middle.tests (h : Middle p n i s) (m : Model Z) (hb : m.boundary=0)
    (hp : 55 ≤ p) (hs : 256 ≤ s) (hi : i ≤ s+4) :
    Tests m p n i 0 s := cost_concentration m hb hp hs hi h.real

theorem middle_length (m : Model Z) (hb : m.boundary=0)
    (hp : 55 ≤ p) (hs : 258 ≤ s) (hi : i ≤ s+2)
    (hn : 100*i*p+47*(s-2)*p ≤ 200*n) :
    tier m p n i 0 s*tier m p (n+2) i 0 s < tier m p (n+1) i 0 s^2 := by
  have hh : Middle p n i (s-2) := hn
  have ht := (hh.tests m hb hp (by omega) (by omega)).length
  rw [Nat.sub_add_cancel (by omega : 2 ≤ s)] at ht
  exact ht

theorem Middle.positive (h : Middle p n i s) (m : Model Z) (hb : m.boundary=0)
    (hp : 55 ≤ p) (hs : 256 ≤ s) (hi : i ≤ s+4) :
    0 < tier m p n i 0 s ∧ 0 < tier m p n i 0 (s+1) := by
  obtain ⟨_,_,_,hh⟩ := h.tests m hb hp hs hi
  simpa only [cost_row] using And.intro hh.row_pos hh.next_pos

end Patterns.Weighted.AxisFlow
