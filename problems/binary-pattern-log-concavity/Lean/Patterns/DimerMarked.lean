import Patterns.DimerMoments

/-! A moment bound for a marked block. It is stable under products
and positive mixtures at the same number of slots. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

def Marked (p h : ℕ) (Y : Coeffs) : Prop :=
  ∀ n : ℕ, 6*(step p ⊛ moment Y) n ≤
    (h:ℝ)*(6*(moment (step p) ⊛ Y) n+(step p ⊛ Y) n)

variable {p h k : ℕ} {X Y : Coeffs}

theorem Marked.add (hx : Marked p h X) (hy : Marked p h Y) : Marked p h (X+Y) := by
  intro n
  simp only [moment_add,Length.add_right,Pi.add_apply]
  linarith only [hx n,hy n]

theorem Marked.scale (hx : Marked p h X) {b : ℝ} (hb : 0 ≤ b) : Marked p h (b • X) := by
  intro n
  simp only [moment_scale,right_scale,Pi.smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hx n) hb]

theorem Marked.extend (hx : Marked p h X) (hy : ∀ i, 0 ≤ Y i) (n : ℕ) :
    6*(step p ⊛ Y ⊛ moment X) n ≤
      (h:ℝ)*(6*(moment (step p) ⊛ Y ⊛ X) n+(step p ⊛ Y ⊛ X) n) := by
  have hle : ∀ i, ((6:ℝ) • (step p ⊛ moment X)) i ≤
      ((h:ℝ) • ((6:ℝ) • (moment (step p) ⊛ X)+step p ⊛ X)) i := hx
  have ht := right_mono hle hy n
  rw [right_scale,right_scale,Length.add_right,right_scale,Length.swap Y (step p),
    Length.swap Y (moment (step p)),Length.swap Y (step p)] at ht
  exact ht

theorem Marked.product (hx : Marked p h X) (hy : Marked p k Y)
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i) :
    Marked p (h+k) (X ⊛ Y) := by
  intro n
  have h₁ := hx.extend hY n
  rw [Length.comm Y X,Length.comm Y (moment X)] at h₁
  rw [moment_product,Length.add_right,Pi.add_apply,Nat.cast_add]
  linarith only [h₁,hy.extend hX n]

theorem marked_unit (p : ℕ) : Marked p 1 unitPart := by
  intro n
  rw [moment_unit,Length.add_right,Pi.add_apply,Length.swap (step p),Nat.cast_one]
  linarith only [marked_leg p unit_kernel.nn n,convolve_nn (step_kernel p).nn unit_kernel.nn n]

theorem marked_free (p c : ℕ) : Marked p c (parts unitPart c) := by
  induction c with
  | zero =>
    have he : moment (parts unitPart 0)=0 := by
      funext i
      cases i <;> simp [moment,parts]
    intro n
    simp [he,convolve]
  | succ c ih =>
    rw [parts,Length.comm]
    have hh : ∀ i, 0 ≤ parts unitPart c i := by
      cases c with
      | zero => intro i; simp [parts]; split <;> norm_num
      | succ c => exact (unit_kernel.factors _ (by omega : 1 ≤ c+1)).reg.nn
    exact ih.product (marked_unit p) hh unit_kernel.nn

theorem marked_step (p : ℕ) : Marked p 1 (step p) := by
  intro n
  rw [Length.comm (step p) (moment (step p)),Nat.cast_one,one_mul]
  exact le_add_of_nonneg_right (convolve_nn (step_kernel p).nn (step_kernel p).nn n)

theorem marked_edge (p : ℕ) {e : ℝ} (he : 0 ≤ e) : Marked p 1 (edge p e) :=
  (marked_step p).add ((marked_unit p).scale he)

end Patterns.Weighted.Dimer
