import Patterns.UniformDelete
import Patterns.UniformReplace

/-!
# Four bounds for the two neighboring scores

After a marked dimer is removed from the left row, use either two or
four short shifts. On the right one full step is enough. The last
inequality is the corresponding upper bound at zero activity.
-/

noncomputable section
namespace Patterns.Weighted.Uniform

variable {Z : ℝ} (m : Model Z) {p r M : ℕ}

theorem mark (hr : r+1 ≤ M) (p s n a : ℕ) :
    extra m p s n (r+2) a ≤ (M:ℝ)*m.z * row m p s n r (a+p) := by
  have ht : (r:ℝ)+1 ≤ M := by exact_mod_cast hr
  exact (delete m _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht m.hz) (nonnegative m _ _ _ _ _))

theorem no_extra (h : r < 2) (p s n a : ℕ) : extra m p s n r a = 0 := by
  rcases (show r = 0 ∨ r = 1 by omega) with h|h <;> simp [h,extra,row,idle]

theorem left_pair (hr : r+3 ≤ M) (hp : 4 ≤ p) (s n a : ℕ) :
    (p:ℝ)^2 * extra m p s n r a ≤ 16*M*m.z * row m p s n r a := by
  rcases lt_or_ge r 2 with h|h
  · rw [no_extra m h,mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) m.hz) (nonnegative m _ _ _ _ _)
  · obtain ⟨r, rfl⟩ : ∃ u, r = u+2 := ⟨r-2, by omega⟩
    have hd := mark m (by omega : r+1 ≤ M) p s n a
    have hh := mul_le_mul_of_nonneg_left (pair m hp s n r a)
      (mul_nonneg (Nat.cast_nonneg M) m.hz)
    linarith only [hh,mul_le_mul_of_nonneg_left hd (sq_nonneg (p:ℝ))]

theorem left_four (hr : r+3 ≤ M) (hp : 8 ≤ p) (s n a : ℕ) :
    (p:ℝ)^4 * extra m p s n r a ≤
      4096*M*m.z * row m p (s+1) n (r+1) a := by
  rcases lt_or_ge r 2 with h|h
  · rw [no_extra m h,mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) m.hz) (nonnegative m _ _ _ _ _)
  · obtain ⟨r, rfl⟩ : ∃ u, r = u+2 := ⟨r-2, by omega⟩
    have hd := mark m (by omega : r+1 ≤ M) p s n a
    have hh := mul_le_mul_of_nonneg_left (quartet m hp s n r a)
      (mul_nonneg (Nat.cast_nonneg M) m.hz)
    linarith only [hh,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (p:ℝ)^4)]

theorem right_extra (hr : r+3 ≤ M) (p s n a : ℕ) :
    (p:ℝ) * extra m p (s+2) n (r+2) a ≤
      (M:ℝ)*m.z*n * row m p (s+1) n (r+1) a := by
  have hd := mark m (by omega : r+1 ≤ M) p (s+2) n a
  have he := mul_le_mul_of_nonneg_left (degree_upper m p (s+1) n r (a+p))
    (Nat.cast_nonneg (α:=ℝ) p)
  have hh : (p:ℝ) * row m p (s+2) n r (a+p) ≤
      n * row m p (s+1) n (r+1) a := by
    linarith only [he,mul_le_mul_of_nonneg_left (step_lower m (le_refl p) (s+1) n r a)
      (Nat.cast_nonneg (α:=ℝ) n)]
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) p),
    mul_le_mul_of_nonneg_left hh (mul_nonneg (Nat.cast_nonneg M) m.hz)]

theorem right_idle (p s n r a : ℕ) :
    row (idle m) p (s+2) n (r+2) a ≤
      (n:ℝ)*p * row m p (s+1) n (r+1) a := by
  have he : (idle m).z = 0 := rfl
  have hh := (block_le (anti (idle m) p (s+2) n (r+1)) p a).trans
    (mul_le_mul_of_nonneg_left
      ((degree_upper (idle m) p (s+1) n (r+1) a).trans
        (mul_le_mul_of_nonneg_left (baseline m _ _ _ _ _) (Nat.cast_nonneg n)))
      (Nat.cast_nonneg p))
  unfold block at hh
  rw [row (idle m) p (s+2) n (r+2),he,zero_mul,add_zero]
  linarith only [hh]

end Patterns.Weighted.Uniform
