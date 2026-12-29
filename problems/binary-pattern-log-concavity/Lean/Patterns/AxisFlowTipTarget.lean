import Patterns.AxisFlowPivotSecondRay
import Patterns.ScoreThreeWindow

/-!
# The common odd reference at the next two cutoffs

Above weight one the first retained odd score is three at both
cutoffs. A linear bound near one and its comparison to the
second ray beyond 3/2 separate the needed length estimates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N P K : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

namespace Third

def target (z : ℝ) := 4/5*(1-4*z^3/(1+2*z)^2)

theorem below (hl : 2 ≤ K) (hu : K ≤ 3) (hz : 1 ≤ z) :
    reference 1 K z ≤ target z := by
  have ho : firstOddAtLeast K = 3 := by unfold firstOddAtLeast; split <;> omega
  apply (min_le_right _ _).trans
  have h : 0 < z := by linarith
  norm_num [ho,oddGap,scale,Switch.loss,Switch.pol,target]
  field_simp
  linarith

theorem line (hz : 1 ≤ z) : target z ≤ 7/9-z/3 := by
  obtain ⟨x,hx,rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ z=1+x := ⟨z-1,by linarith,by ring⟩
  unfold target
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem crosses (hz : 3/2 ≤ z) : target z ≤ (2-z)/3 := by
  obtain ⟨x,hx,rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ z=3/2+x := ⟨z-3/2,by linarith,by ring⟩
  unfold target
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem far (hp : 2 ≤ c.p) (hz : 3/2 ≤ z) (hi : 0 < c.row z c.k) :
    target z < c.gap z := by
  have hz' : 0 ≤ z := by linarith
  apply (crosses hz).trans_lt
  rw [← second_reference hz']
  exact second_strict hz' ⟨hp,c.hk⟩ hi

theorem six (hp : 6 ≤ c.p) (hk : 4 ≤ c.k) (hz : 1 ≤ z)
    (hi : 0 < c.row z c.k) : target z < c.gap z := by
  have ⟨hr,_,hs⟩ := slot_range c
  have hm : (orderAt c:ℝ) ≤ (c.k:ℝ)+1 := by exact_mod_cast (show orderAt c ≤ c.k+1 by omega)
  have hl : 4 ≤ (c.k:ℝ) := by exact_mod_cast hk
  have hg : 7/9 < ((c.k:ℝ)+1)/((orderAt c:ℝ)+1) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  exact (line hz).trans_lt ((sub_lt_sub_right hg _).trans_le
    (six_lift_gap hp hk (zero_le_one.trans hz) hi))

end Third

end Patterns.Weighted.AxisFlow
