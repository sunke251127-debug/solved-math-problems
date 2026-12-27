import Patterns.AxisFlowCoreBox
import Patterns.AxisFlowSaddleWitness

/-!
# The retained arc suffices for the high-width obstruction

There is no unknown row value or derivative
in either alternative on the retained arc.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand AxisPressure LocalAxis

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g L : ℝ} {X : ℂ} {f F : ArcTriple}

def CoreContact (c : Center) (z : ℝ) : Prop :=
  ∃ x, CoreScope c z x ∧ ∃ h : SaddlePoint c z x, ∃ d F,
    h.centralBox d F ∧ coreThreat d c z x F

theorem core_contact (h : SaddlePoint c z x) (hr : h.range) (he : h.exception) :
    CoreContact c z :=
  ⟨x,h.core_scope hr,h,h.core_exception hr he⟩

theorem core_witness (hp : 1 ≤ P) (hh : High P K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ t ∈ valid P K, ∃ z < t, 0 < firstCoeff P (firstOddAtLeast K) z ∧
      ∃ c : Center, (c.p < 55 ∧ (Point P K .left z c ∨ Point P K .right z c)) ∨
        (c.fits P K ∧ CoreContact c z) := by
  obtain ⟨t,ht,z,hz,ha,c,h|⟨hc,x,H,hr,he⟩⟩ := saddle_witness hp hh hn
  · exact ⟨t,ht,z,hz,ha,c,.inl h⟩
  exact ⟨t,ht,z,hz,ha,c,.inr ⟨hc,core_contact H hr he⟩⟩

theorem core_wide (hp : 55 ≤ P) (hk : 278 ≤ K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ ∃ z, CoreContact c z := by
  obtain ⟨c,hc,z,x,H,hr,he⟩ := saddle_wide hp hk hn
  exact ⟨c,hc,z,core_contact H hr he⟩

end Patterns.Weighted.AxisFlow
