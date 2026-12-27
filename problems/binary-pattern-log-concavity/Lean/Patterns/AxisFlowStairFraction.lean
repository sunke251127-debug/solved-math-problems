import Patterns.AxisFlowStairSurplus

/-!
# The boundary fraction of a fixed dimer count

Taking the boundary removes one site before the
dimer positions are chosen. Its relative multiplicity
is the fraction of currently available ordinary sites.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n a b c d i j s r q u v k h t : ℕ} {x y z w e : ℝ} {f g : ℕ → ℝ}

def edgePart (b r i : ℕ) := (b:ℝ)*(↑(r-2*i:ℕ)/↑(r-i:ℕ))

theorem edgePart_nn (b r i : ℕ) : 0 ≤ edgePart b r i := by
  unfold edgePart
  positivity

theorem edgePart_le (hb : b ≤ 1) (r i : ℕ) : edgePart b r i ≤ 1 := by
  have hh : (b:ℝ) ≤ 1 := by exact_mod_cast hb
  unfold edgePart
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (↑(r-2*i:ℕ):ℝ)/↑(r-i:ℕ))).trans ?_
  rw [one_mul]
  by_cases he : r-i=0
  · simp [he]
  exact (div_le_one (by exact_mod_cast (show 0 < r-i by omega))).mpr
    (by exact_mod_cast (show r-2*i ≤ r-i by omega))

theorem edgePart_step (b : ℕ) (hi : 2*(i+1) ≤ r) :
    edgePart b r (i+1) ≤ edgePart b r i := by
  unfold edgePart
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht : 0 < (↑(r-(i+1):ℕ):ℝ) := by exact_mod_cast (show 0 < r-(i+1) by omega)
  have hu : 0 < (↑(r-i:ℕ):ℝ) := by exact_mod_cast (show 0 < r-i by omega)
  rw [div_le_div_iff₀ ht hu,Nat.cast_sub hi,Nat.cast_sub (by omega : i ≤ r),
    Nat.cast_sub (by omega : 2*i ≤ r),Nat.cast_sub (by omega : i+1 ≤ r)]
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) r]

theorem edgePart_mul (b : ℕ) (hi : 2*i ≤ r) :
    (↑((r+1-i).choose i):ℝ)*edgePart b (r+1) i = b*↑((r-i).choose i) := by
  have ht : 0 < (↑(r+1-i:ℕ):ℝ) := by exact_mod_cast (show 0 < r+1-i by omega)
  have he : (↑((r-i).choose i):ℝ)*↑(r+1-i:ℕ) =
      (↑((r+1-i).choose i):ℝ)*↑(r+1-2*i:ℕ) := by
    rw [show r+1-2*i=(r-i+1)-i by omega,show r+1-i=r-i+1 by omega]
    exact_mod_cast Nat.choose_mul_succ_eq (r-i) i
  rw [edgePart,← mul_div_assoc,← mul_div_assoc,(div_eq_iff ht.ne')]
  linarith only [congrArg (fun x : ℝ => (b:ℝ)*x) he]

end Patterns.Weighted.AxisFlow
