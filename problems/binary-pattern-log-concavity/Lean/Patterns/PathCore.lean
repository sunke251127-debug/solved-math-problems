import Patterns.PathFirst

/-! The unweighted binomial factor is the one in Patterns.Newton.
Here the first-edge correction is separated and the scalar field is real. -/

noncomputable section
namespace Patterns.EdgePath
namespace Law
open Finset
variable {relaxed : Bool} (w : Law relaxed)

/-- Reversed coefficients of the unshifted row, divided by the corresponding
binomial coefficient.  Here r = 2h+p with p either zero or one. -/
def core (h p D j : ℕ) : ℝ :=
  if j ≤ h then ((h+p+j).choose (h-j) : ℝ) / D.choose j else 0

def rate (h p D j : ℕ) : ℝ :=
  if j < h then
    ((h:ℝ)+p+j+1) / (2*(2*(j:ℝ)+2*p+1)) * (((h:ℝ)-j) / ((D:ℝ)-j))
  else 0

theorem core_next {h p D j : ℕ} (hp : p ≤ 1) (hD : h ≤ D) :
    core h p D (j+1) = core h p D j * rate h p D j := by
  by_cases hj : j < h
  · have hden : 0 < (D.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hden' : 0 < (D.choose (j+1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hjD : (j:ℝ) < D := by exact_mod_cast (show j < D by omega)
    let a := h+p+j
    let b := h-(j+1)
    have hab : b ≤ a := by dsimp [a,b]; omega
    have h1 := Nat.choose_mul_succ_eq a b
    have h2 := Nat.choose_succ_right_eq a b
    have hx : (a+1).choose b * (a+1-b) * (a-b) =
        a.choose (b+1) * (a+1) * (b+1) := by
      rw [← h1]
      calc
        _ = (a.choose b * (a-b)) * (a+1) := by ring
        _ = _ := by rw [← h2]; ring
    have ha : a-b = 2*j+p+1 := by dsimp [a,b]; omega
    have hb : a+1-b = 2*j+p+2 := by dsimp [a,b]; omega
    have hc : b+1 = h-j := by dsimp [b]; omega
    rw [ha,hb,hc] at hx
    have he : (2*j+p+2)*(2*j+p+1) = 2*(j+1)*(2*j+2*p+1) := by
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> ring
    have hx' : ((a+1).choose b : ℝ) * ((2*j+p+2:ℕ):ℝ) * ((2*j+p+1:ℕ):ℝ) =
        (a.choose (h-j):ℝ) * ((a+1:ℕ):ℝ) * ((h-j:ℕ):ℝ) := by exact_mod_cast hx
    have hy : (D.choose (j+1) : ℝ) * ((j:ℝ)+1) =
        (D.choose j : ℝ) * ((D:ℝ)-j) := by
      rw [← Nat.cast_sub (show j ≤ D by omega)]
      exact_mod_cast Nat.choose_succ_right_eq D j
    have hpar : ((2*j+p+2:ℕ):ℝ) * ((2*j+p+1:ℕ):ℝ) =
        2*((j:ℝ)+1)*(2*(j:ℝ)+2*p+1) := by exact_mod_cast he
    have htop : h+p+(j+1) = a+1 := by dsimp [a]; omega
    simp only [core, rate, if_pos (show j+1 ≤ h by omega), if_pos (le_of_lt hj),
      if_pos hj, htop]
    change ((a+1).choose b : ℝ) / D.choose (j+1) = _
    rw [mul_assoc, hpar] at hx'
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (le_of_lt hj)] at hx'
    have haQ : (a:ℝ) = (h:ℝ)+p+j := by simp [a]
    rw [haQ] at hx'
    have hs : 0 < 2 * (2*(j:ℝ)+2*p+1) := by positivity
    field_simp [ne_of_gt hden, ne_of_gt hden', ne_of_gt (sub_pos.mpr hjD),
      ne_of_gt hs]
    linear_combination (norm := (simp only [a]; ring))
      (D.choose (j+1) : ℝ) * hx' -
      ((a+1).choose b : ℝ) * (2*(2*(j:ℝ)+2*p+1)) * hy
  · simp [core, rate, hj, show ¬ j+1 ≤ h by omega]

-- The two factors of the adjacent-coefficient rate are decreasing
-- separately. Their product controls all two-by-two coefficient minors.
/-- Shift the tile count to start at zero, with binomial normalization. -/
def normalized (h p D j : ℕ) : ℝ :=
  w.tile (2*h+p) (h+p+j) / (D.choose j:ℝ)

def linear (h p j : ℕ) : ℝ :=
  ((h:ℝ)+p+j)*w.z + (w.c-w.z)*((h:ℝ)-j)

theorem linear_pos {h p j : ℕ} (hp : 1 ≤ h+p) (hj : j ≤ h) (hz : 0 < w.z) :
    0 < w.linear h p j := by
  have hs : (0:ℝ) < h+(p:ℝ)+j := by exact_mod_cast (show 0 < h+p+j by omega)
  have hj' : (j:ℝ) ≤ h := by exact_mod_cast hj
  unfold linear
  nlinarith only [mul_pos hs hz, mul_nonneg (sub_nonneg.mpr w.le_twice)
    (sub_nonneg.mpr hj'), mul_nonneg (show (0:ℝ) ≤ p+2*(j:ℝ) by positivity) hz.le]

theorem normalized_nn (h p D j : ℕ) : 0 ≤ w.normalized h p D j :=
  div_nonneg (w.tile_nn _ _) (Nat.cast_nonneg _)

theorem normalized_factor {h p j : ℕ} (D : ℕ) (hp : 1 ≤ h+p) (hj : j ≤ h) :
    ((h:ℝ)+p+j)*w.z*w.normalized h p D j =
       w.linear h p j * w.z^(h-j) * core h p D j := by
  have he := w.tile_factor (2*h+p) (h+p+j) (by omega) (by omega)
  rw [T, if_pos (show h+p+j ≤ 2*h+p by omega), show 2*h+p-(h+p+j)=h-j by omega] at he
  push_cast at he
  simp only [normalized, linear, core, if_pos hj]
  rw [← mul_div_assoc, ← mul_div_assoc, he]
  ring

end Law
end Patterns.EdgePath
