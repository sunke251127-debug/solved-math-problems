import Patterns.AxisFlowSixEdgeBound

/-!
# The five endpoint comparisons

At the smallest score the two cases with index sum two
need the lower bound four on the free count. In the other
cases the row itself already supplies that bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Packed

variable {a b c d x t h : ℝ}

namespace SixEdge

def test {α : Type} [Add α] [Mul α] [Sub α] [∀ n, OfNat α n] (d j s : α) : α :=
  let k := 2*(d+j)
  4*(26*(s+1)+5)*(k+2)*d*(j+2*d)*(s+1)-54*(k+1)*(s+2*d)*(s+2*d)*(k+2-j)

theorem first (hc : 0 ≤ c) :
    0 ≤ test 1 1 (4+c) := by
  refine Term.nonneg (test 1 1 (4+varC))
    (k:=48) ?_ (x:=(0,0,c,0)) ⟨le_rfl,le_rfl,hc,le_rfl⟩
  decide +kernel

theorem second (hc : 0 ≤ c) :
    0 ≤ test 2 0 (4+c) := by
  refine Term.nonneg (test 2 0 (4+varC))
    (k:=48) ?_ (x:=(0,0,c,0)) ⟨le_rfl,le_rfl,hc,le_rfl⟩
  decide +kernel

theorem large_sep (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ test (a+3) b (2*(a+3+b)-2+c) := by
  refine Term.nonneg (test (varA+3) varB (2*(varA+3+varB)-2+varC))
    (k:=48) ?_ (x:=(a,b,c,0)) ⟨ha,hb,hc,le_rfl⟩
  decide +kernel

theorem both (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ test (a+2) (b+1) (2*(a+2+(b+1))-2+c) := by
  refine Term.nonneg (test (varA+2) (varB+1) (2*(varA+2+(varB+1))-2+varC))
    (k:=48) ?_ (x:=(a,b,c,0)) ⟨ha,hb,hc,le_rfl⟩
  decide +kernel

theorem large_slot (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ test (a+1) (b+2) (2*(a+1+(b+2))-2+c) := by
  refine Term.nonneg (test (varA+1) (varB+2) (2*(varA+1+(varB+2))-2+varC))
    (k:=48) ?_ (x:=(a,b,c,0)) ⟨ha,hb,hc,le_rfl⟩
  decide +kernel

end SixEdge

end Patterns.Weighted.AxisFlow
