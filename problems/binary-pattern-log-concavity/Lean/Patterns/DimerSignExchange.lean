import Patterns.DimerSignFactors
import Patterns.DimerSignBracket

/-!
# The exact paired difference after exchanging indices

Divide a tiling weight by one plus the number of single steps.
The two terms of each adjacent binomial pair now share the
same factor. No division by an endpoint binomial is needed.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {a h x y : ℤ}

def exchange (a h x y : ℤ) :=
  bin (a-x) (x-1) * bin (a-y) (y+h+1) - W a x * bin (a-y) (y+h)

def paired (a h x y : ℤ) := exchange a h x y + exchange a h y x

def unit (a x : ℤ) := W a x / ((a:ℝ)-2*x+1)

theorem unit_nonneg (hx : 2*x ≤ a) : 0 ≤ unit a x := by
  have hp : 2*(x:ℝ) ≤ a := by exact_mod_cast hx
  exact div_nonneg (W_nonneg _ _) (by linarith)

theorem unit_mul (hx : 2*x ≤ a) :
    unit a x * ((a:ℝ)-2*x+1) = W a x := by
  have hp : 2*(x:ℝ) ≤ a := by exact_mod_cast hx
  exact div_mul_cancel₀ _ (by linarith)

theorem unit_prev (hx : 2*x ≤ a) : bin (a-x) (x-1) = unit a x * x := by
  have hp : 2*(x:ℝ) ≤ a := by exact_mod_cast hx
  have he := horizontal (a-x) (x-1)
  rw [sub_add_cancel,Int.cast_sub,Int.cast_one,sub_add_cancel,Int.cast_sub,
    show (a:ℝ)-x-(x-1)=a-2*x+1 by ring] at he
  rw [unit,div_mul_eq_mul_div,eq_div_iff (by linarith)]
  exact he.symm

theorem unit_center (hh : h=0 ∨ h=1) (hy : 0 ≤ y) (ha : 2*y ≤ a) :
    bin (a-y) (y+h) = unit a y * g a h y * ((y:ℝ)+h+1) := by
  have hp : 0 ≤ (y:ℝ) := by exact_mod_cast hy
  have hq : 0 ≤ (h:ℝ) := by exact_mod_cast (show 0 ≤ h by omega)
  rw [offset_eq hh hy,← unit_mul ha,g]
  generalize unit a y = u
  field_simp <;> ring

theorem unit_after (hh : h=0 ∨ h=1) (hy : 0 ≤ y) (ha : 2*y ≤ a) :
    bin (a-y) (y+h+1) = unit a y * g a h y * ((a:ℝ)-2*y-h) := by
  have hp : 0 ≤ (y:ℝ) := by exact_mod_cast hy
  have hq : 0 ≤ (h:ℝ) := by exact_mod_cast (show 0 ≤ h by omega)
  have he := horizontal (a-y) (y+h)
  rw [Int.cast_add,Int.cast_sub,unit_center hh hy ha] at he
  apply mul_right_cancel₀ (show (y:ℝ)+h+1 ≠ 0 by positivity)
  rw [he]
  ring

theorem exchange_eq (hh : h=0 ∨ h=1) (hy : 0 ≤ y)
    (hu : 2*x ≤ a) (hv : 2*y ≤ a) :
    exchange a h x y = unit a x * unit a y * g a h y *
      (((a:ℝ)+h+2)*x-((a:ℝ)+1)*((y:ℝ)+h+1)) := by
  rw [exchange,unit_prev hu,unit_after hh hy hv,unit_center hh hy hv,← unit_mul hu]
  ring

theorem paired_eq (hh : h=0 ∨ h=1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 2*x ≤ a) (hv : 2*y ≤ a) :
    paired a h x y = (unit a x * unit a y/2) *
      bracket (2*(a:ℝ)+h+3) (((h:ℝ)+1)*(2*(a:ℝ)+2-((x:ℝ)+y)))
        ((y:ℝ)-x) (g a h x) (g a h y) := by
  rw [paired,exchange_eq hh hy hu hv,exchange_eq hh hx hv hu,bracket]
  ring

end Patterns.Weighted.DimerSign
