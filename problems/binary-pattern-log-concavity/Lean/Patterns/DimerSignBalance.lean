import Patterns.DimerSignKernel

/-!
# Balance the two slacks

The basic step compares two consecutive values of the ratio.
Iteration works for arbitrary integer slacks, including those
outside the positive support.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {x y u v : ℤ}

theorem D_pair (s : ℕ) (h : x ≤ y) :
    D s x * D s (y+1) ≤ D s (x+1) * D s y := by
  rcases lt_or_ge x 0 with hx|hx
  · rw [D_neg _ hx,zero_mul]
    exact mul_nonneg (D_nonneg _ _) (D_nonneg _ _)
  have hx' : 0 ≤ (x:ℝ) := by exact_mod_cast hx
  have hy' : (x:ℝ) ≤ y := by exact_mod_cast h
  have hz : 0 < ((x:ℝ)+1)*((y:ℝ)+1) := by
    have : 0 ≤ (y:ℝ) := hx'.trans hy'
    positivity
  apply le_of_mul_le_mul_right _ hz
  calc
    _ = D s x * D s y * (((s:ℝ)+y+1)*(x+1)) := by
      rw [show D s x*D s (y+1)*(((x:ℝ)+1)*(y+1)) =
        D s x * (D s (y+1)*(y+1)) * (x+1) by ring,D_ratio]
      ring
    _ ≤ D s x * D s y * (((s:ℝ)+x+1)*(y+1)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (D_nonneg _ _) (D_nonneg _ _))
      linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (sub_nonneg.mpr hy')]
    _ = _ := by
      rw [show D s (x+1)*D s y*(((x:ℝ)+1)*(y+1)) =
        D s y * (D s (x+1)*(x+1)) * (y+1) by ring,D_ratio]
      ring

theorem D_steps (s : ℕ) (x y : ℤ) (h : x ≤ y) (b : ℕ) :
    D s (x-b) * D s (y+b) ≤ D s x * D s y := by
  induction b with
  | zero => simp
  | succ b ih =>
    have he := D_pair s (show x-(b.succ:ℤ) ≤ y+b by omega)
    rw [show x-(b.succ:ℤ)+1=x-b by omega,show y+b+1=y+(b.succ:ℤ) by omega] at he
    exact he.trans ih

theorem balance (s : ℕ) (ht : x+y=u+v) (hu : u ≤ x) (hv : u ≤ y) :
    D s u * D s v ≤ D s x * D s y := by
  rcases le_total x y with h|h
  · have he := D_steps s x y h (x-u).toNat
    rw [show x-((x-u).toNat:ℤ)=u by omega,show y+((x-u).toNat:ℤ)=v by omega] at he
    exact he
  have he := D_steps s y x h (y-u).toNat
  rw [show y-((y-u).toNat:ℤ)=u by omega,show x+((y-u).toNat:ℤ)=v by omega] at he
  exact he.trans_eq (mul_comm _ _)

end Patterns.Weighted.DimerSign
