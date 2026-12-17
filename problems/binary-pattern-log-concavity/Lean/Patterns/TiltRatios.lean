import Patterns.TiltOutput

/-! Adjacent ratios in both directions. An infinite positive reference
needs the forward and backward inequalities only at finite indices. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

variable {m i : ℕ} {f : Coeffs}

def rightRatio (f : Coeffs) (i : ℕ) := f (i+1) / f i
def leftRatio (f : Coeffs) (i : ℕ) := prev f i / f i

def Curved (q : Coeffs) (i : ℕ) := 2*q (i+1) ≤ q i + q (i+2)

structure InfiniteRef (f : Coeffs) : Prop where
  pos : ∀ i, 0 < f i
  up : ∀ i, Curved (rightRatio f) i
  down : ∀ i, Curved (leftRatio f) i

theorem curve_iff (hf : Base m f) (hi : i+2 ≤ m) :
    0 ≤ curve f i ↔ Curved (rightRatio f) i := by
  have h₀ := hf.pos i (by omega)
  have h₁ := hf.pos (i+1) (by omega)
  have h₂ := hf.pos (i+2) hi
  unfold Curved rightRatio
  have he : (f i*f (i+1)*f (i+2)) *
      (f (i+1)/f i + f (i+3)/f (i+2) - 2*(f (i+2)/f (i+1))) = curve f i := by
    unfold curve
    field_simp
    ring
  rw [← he,mul_nonneg_iff_of_pos_left (by positivity),sub_nonneg]

theorem rev_ratio (_hf : Base m f) (hi : i ≤ m) :
    rightRatio (rev m f) i = leftRatio f (m-i) := by
  unfold rightRatio leftRatio prev
  rcases hi.eq_or_lt with h|h
  · subst i
    simp [rev]
  · rw [rev_val _ (by omega : i+1 ≤ m),rev_val _ hi,
      if_neg (by omega : m-i ≠ 0),Nat.sub_sub]

theorem ref_of_ratios (hf : Base m f)
    (hu : ∀ i, i+2 ≤ m → Curved (rightRatio f) i)
    (hd : ∀ i, i+2 ≤ m → Curved (leftRatio f) i) : Ref m f := by
  refine ref_of_curves hf (fun i hi => (curve_iff hf hi).mpr (hu i hi)) ?_
  intro i hi
  apply (curve_iff hf.rev hi).mpr
  unfold Curved
  rw [rev_ratio hf (by omega : i+1 ≤ m),rev_ratio hf (by omega : i ≤ m),rev_ratio hf hi]
  have hh := hd (m-(i+2)) (by omega)
  unfold Curved at hh
  rwa [show m-(i+2)+1=m-(i+1) by omega,show m-(i+2)+2=m-i by omega,
    add_comm (leftRatio f (m-(i+2)))] at hh

theorem ratio_inverse (f : Coeffs) (i : ℕ) :
    leftRatio f (i+1) = (rightRatio f i)⁻¹ := by simp [leftRatio,prev,rightRatio]

theorem InfiniteRef.decreasing (hf : InfiniteRef f) (i : ℕ) :
    rightRatio f (i+1) < rightRatio f i := by
  have step (l : ℕ) : leftRatio f l < leftRatio f (l+1) := by
    induction l with
    | zero =>
      rw [show leftRatio f 0 = 0 by simp [leftRatio,prev],ratio_inverse]
      exact inv_pos.mpr (div_pos (hf.pos _) (hf.pos _))
    | succ l ih =>
      have hv := hf.down l
      unfold Curved at hv
      linarith
  have hv := step (i+1)
  rw [ratio_inverse,ratio_inverse] at hv
  exact (inv_lt_inv₀ (div_pos (hf.pos _) (hf.pos _))
    (div_pos (hf.pos _) (hf.pos _))).mp hv

end Patterns.Relative
