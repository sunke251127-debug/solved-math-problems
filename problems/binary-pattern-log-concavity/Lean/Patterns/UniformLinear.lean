import Patterns.UniformProduct
import Patterns.UniformSpace
import Patterns.UniformShort

/-!
# A linear perturbation of the adjacent product

This is an inequality between rows. It makes no positivity assumption
on the middle entry and needs no log-concavity premise at any activity.
-/

noncomputable section
namespace Patterns.Weighted.Uniform

variable {Z : ℝ} (m : Model Z) {p n s r a M : ℕ}

theorem linear (hb : m.boundary ≤ 1) (ha : a ≤ 1) (hr : r+3 ≤ M)
    (hs : s+3 ≤ M) (hp : 16*M ≤ p) (n : ℕ) :
    (p:ℝ)^2 * (row m p s n r a * row m p (s+2) n (r+2) a -
      row (idle m) p s n r a * row (idle m) p (s+2) n (r+2) a) ≤
      8704*(M:ℝ)^4*m.z * row m p (s+1) n (r+1) a ^ 2 := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hm : (1:ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hm' := zero_le_one.trans hm
  have hn' := Nat.cast_nonneg (α:=ℝ) n
  have hB := nonnegative m p (s+1) n (r+1) a
  have hX := extra_nonneg m p s n r a
  have hY := right_extra m hr p s n a
  rcases lt_or_ge n (a+p) with hn|hn
  · have h₁ := sub_eq_zero.mp (inactive m hn s r)
    have h₂ := sub_eq_zero.mp (inactive m hn (s+2) (r+2))
    rw [h₁,h₂,sub_self,mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) m.hz) (sq_nonneg _)
  rcases le_or_gt (a+r/2*p+p) n with hi|hi
  · have hA := space m (Or.inr rfl) ha hr hs hp le_rfl hi
    have h₁ := times_idle hp'.le hn' hm' m.hz hB hX hA
      (left_pair m hr (by omega : 4 ≤ p) s n a) (right_idle m p s n r a)
    have h₂ := times_right hp'.le hm' m.hz (nonnegative m _ _ _ _ _) hB hA hY
    unfold extra at h₁ h₂
    linarith only [h₁,h₂]
  have hA := idle_space m ha hr hs hp hn
  have hl : n ≤ M*p :=
    hi.le.trans (length_le ha hr le_rfl (by omega : 0 < p) le_rfl)
  have hl' : (n:ℝ) ≤ M*(p:ℝ) := by exact_mod_cast hl
  have h₁ := times_short hp' hm m.hz hB hX hl' (left_four m hr (by omega : 8 ≤ p) s n a)
    (right_short m hb (by omega : 1 ≤ p) hr hi s)
  have h₂ := times_right hp'.le hm' m.hz (nonnegative (idle m) _ _ _ _ _) hB hA hY
  unfold extra at h₁ h₂
  linarith only [h₁,h₂]

end Patterns.Weighted.Uniform
