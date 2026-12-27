import Patterns.UniformRectangle
import Patterns.UniformDelete

/-!
# When the available shift range contains a full block

If p is still available after the largest possible dimer cost,
the rectangle estimate applies to the weighted row. At activity zero
it suffices that p is available before paying for any dimers.
-/

noncomputable section
namespace Patterns.Weighted.Uniform

variable {p q n r s a M : ℕ}

theorem length_le (ha : a ≤ 1) (hr : r+3 ≤ M) (hq : q ≤ p)
    (hp : 0 < p) {N : ℕ} (h : p ≤ N) :
    a+r/2*q+N ≤ M*N := by
  have hk : r/2+2 ≤ M := by omega
  calc
    _ ≤ N+r/2*N+N := Nat.add_le_add (Nat.add_le_add (by omega)
      (Nat.mul_le_mul_left _ (hq.trans h))) le_rfl
    _ = (r/2+2)*N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hk

variable {Z : ℝ} (m : Model Z)

theorem space (hz : m.z = 0 ∨ q = p) (ha : a ≤ 1) (hr : r+3 ≤ M) (hs : s+3 ≤ M)
    (hp : 16*M ≤ p) (hq : q ≤ p) (hn : a+r/2*q+p ≤ n) :
    (n:ℝ)*p * row m p s n r a ≤
      512*(M:ℝ)^3 * row m p (s+1) n (r+1) a := by
  let N := n - (a+r/2*q)
  have he : n = a+r/2*q+N := by dsimp [N]; omega
  have ht : p ≤ N := by omega
  have hl := length_le ha hr hq (by omega) ht
  exact ample m hz he (by omega) hp ht (he.le.trans hl) (by omega)

theorem idle_space (ha : a ≤ 1) (hr : r+3 ≤ M) (hs : s+3 ≤ M)
    (hp : 16*M ≤ p) (hn : a+p ≤ n) :
    (n:ℝ)*p * row (idle m) p s n r a ≤
      512*(M:ℝ)^3 * row m p (s+1) n (r+1) a := by
  have he : (idle m).z = 0 := rfl
  exact (space (idle m) (Or.inl he) ha hr hs hp (Nat.zero_le p) (by simpa using hn)).trans
    (mul_le_mul_of_nonneg_left (baseline m _ _ _ _ _) (by positivity))

end Patterns.Weighted.Uniform
