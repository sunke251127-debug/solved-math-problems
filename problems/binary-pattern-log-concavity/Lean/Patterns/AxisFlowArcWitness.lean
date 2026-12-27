import Patterns.AxisFlowArcBounds
import Patterns.AxisFlowSpeedWitness

/-!
# Circle estimates required by a third component

The same finite center must defeat every admissible
choice of radius, length mark and geometric scale.
The weight still uses the original cutoff P.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand AxisPressure LocalAxis

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X : ℂ}

def ArcObstruction (P K : ℕ) (z : ℝ) (c : Center) : Prop :=
  Below c ∧ AboveFloor c ∧
    z/(P:ℝ)^2 < 85*((c.k:ℝ)+1)*((firstOddAtLeast K:ℝ)+2) ∧
    ((Point P K .left z c ∧ z/(c.p:ℝ)^2 < 506 ∧ 966/1000 < c.gap z ∧
        ∀ A : ArcPanel, 0 ≤ A.adjust → ∀ x : ℝ, 0 < x → A.bound c z x < 3/100) ∨
     (Point P K .right z c ∧ 756*(P:ℝ)^2 < z ∧ c.gap z < 944/1000 ∧
        (c.gap z < 0 ∨ z/(c.p:ℝ)^2 < (c.k:ℝ)^2/36) ∧
        ∀ A : ArcPanel, A.adjust ≤ 0 → ∀ x : ℝ, 0 < x → 1/4 < A.bound c z x))

theorem arc_witness (hp : 55 ≤ P) (hk : 278 ≤ K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ z, 0 < firstCoeff P (firstOddAtLeast K) z ∧ ∃ c : Center,
      ArcObstruction P K z c := by
  obtain ⟨z,hz,c,h,hl,hu⟩ := short_witness hp hk hn
  have hw := h.1.1
  have hs := h.1.2.1
  refine ⟨z,hz,c,hl,?_⟩
  rcases h.2 with ⟨ha,hf,_⟩|⟨ha,hf,he,_⟩
  · have ht := (short_contact_data ha (by omega) (by omega) hw hs hl).1
    have hv := zero_lt_one.trans (ha.arithmetic (by omega) (by omega)).2
    exact ⟨ht,hu,.inl ⟨ha,hf.1,hf.2.1,fun A had _ hx =>
      (A.bound_lower ha (by omega) hv hx had).trans_lt hf.2.2.1⟩⟩
  have ht := (short_contact_data ha (by omega) (by omega) hw hs hl).1
  have hv := zero_lt_one.trans (ha.arithmetic (by omega) (by omega)).2
  rw [max_eq_left hp] at he
  exact ⟨ht,hu,.inr ⟨ha,he,hf.1,hf.2.2.2,fun A had _ hx =>
    hf.2.1.trans_le (A.bound_upper ha (by omega) hv hx had)⟩⟩

end Patterns.Weighted.AxisFlow
