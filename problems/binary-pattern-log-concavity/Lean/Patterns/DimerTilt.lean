import Patterns.DimerConeOrder

/-! Tilted comparisons with shift 0 or 1. Positivity and
monotonicity of the free factor handle transitions into the support. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

def localTilt (t : ℕ) (a : ℝ) (X Y : Coeffs) : ℝ :=
  ((t:ℝ)-a)*(X t*(Y (t+1)+2*((unitPart ⊛ Y) t+Y t))+
              Y t*(X (t+1)+2*((unitPart ⊛ X) t+X t)))-
  ((t:ℝ)+1-a)*(X (t+1)*(Y t+2*(unitPart ⊛ Y) t)+Y (t+1)*(X t+2*(unitPart ⊛ X) t))

def halfSum (X : Coeffs) := (1/2:ℝ) • X+unitPart ⊛ X
def markedShift (a : ℝ) (X : Coeffs) (n : ℕ) := ((n:ℝ)-a)*X n

variable {p h l : ℕ} {us : List Grid.Corner} {X : Coeffs}

theorem Cone.local_tilt (hx : Cone p h l us X) (hp : 3 ≤ p) (hl : 1 ≤ l)
    {a : ℤ} (ok : Grid.Good (Grid.tilt h l a) us) (t : ℕ) (ht : 1 ≤ t) :
    0 ≤ localTilt t a X X := by
  apply hx.polar hx
  · intros; unfold localTilt; ring
  · intros; simp only [localTilt,Pi.add_apply,Length.add_right]; ring
  · intros; simp only [localTilt,Pi.smul_apply,smul_eq_mul,right_scale]; ring
  intro u hu v hv
  have hh : (0:ℝ) ≤ (Grid.tilt h l a u v p t:ℝ) := by exact_mod_cast ok u hu v hv p t hp ht
  simp only [localTilt,corner_extra,corner_eq _ _ _ hl,corner_eq _ _ _ (show 1 ≤ l+1 by omega)]
  push_cast [Grid.tilt] at hh
  exact hh

theorem Cone.tilt (hx : Cone p h l us X) (hp : 3 ≤ p) (hl : 1 ≤ l)
    {a : ℤ} (ha : a ≤ 1) (ok : Grid.Good (Grid.tilt h l a) us) :
    Precedes (markedShift a X) (halfSum X) := by
  have hn := hx.free.nn
  have h0 := hx.free.zero hl
  have hm := hx.free.monotone hl
  have he : halfSum X 0=0 := by simp [halfSum,h0,convolve]
  apply from_adjacent (X:=markedShift a X)
  · intro i
    cases i with
    | zero => simp [markedShift,h0]
    | succ i =>
      apply mul_nonneg _ (hn _)
      rw [Nat.cast_succ]
      have := (show (a:ℝ) ≤ 1 by exact_mod_cast ha)
      linarith only [this,Nat.cast_nonneg (α:=ℝ) i]
  · exact fun i => add_nonneg (mul_nonneg (by norm_num) (hn i)) (convolve_nn unit_kernel.nn hn _)
  · apply monotone_nat_of_le_succ
    intro n
    simp only [halfSum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,unit_step]
    linarith only [hm (Nat.le_succ n),hn n]
  intro n
  rcases eq_or_ne n 0 with hh|hh
  · subst n
    simp [he,markedShift,h0]
  have ht := hx.local_tilt hp hl ok n (by omega)
  unfold localTilt at ht
  simp only [markedShift,halfSum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,unit_step,Nat.cast_succ]
  linarith only [ht]

theorem Cone.slope (hx : Cone p h l us X) (hp : 3 ≤ p) (hl : 1 ≤ l)
    (ok : Grid.Good (Grid.tilt h l 0) us) : Slope X := by
  have he : markedShift ((0:ℤ):ℝ) X=moment X := by funext i; simp [markedShift,moment]
  rw [Slope,← he]
  exact hx.tilt hp hl (by decide) ok

end Patterns.Weighted.Dimer
