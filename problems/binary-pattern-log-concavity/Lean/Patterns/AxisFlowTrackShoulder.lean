import Patterns.AxisFlowTrackPrimitive

/-!
# An integrated error for the first outer interval

The upper endpoint may depend on all the integer
and real parameters. The final cost uses only
the width divided by the per-slot standard deviation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real ComplexConjugate

def trackCost (q : ℝ) := 5/10^14*(1+trackBudget q*(10/41))

theorem track_cost_pos (hq : 0 ≤ q) : 0 < trackCost q := by
  unfold trackCost trackBudget
  positivity

theorem SaddlePoint.track_outer (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z) (hv : 10 ≤ v)
    (ht : (c.p:ℝ)*v ≤ 2*waveSD c z x) (d : ArcSide) (m : WaveMode) (w : WavePart) :
    |∫ u in (10:ℝ)..v, h.track d w m u| ≤ trackCost (trackRatio c z x) := by
  have hp : 0 < (c.p:ℝ) := Nat.cast_pos.mpr c.hp
  have hq := h.track_ratio_pos
  have hb : 0 ≤ 5/10^14*trackBudget (trackRatio c z x) := by
    unfold trackBudget
    positivity
  have hh := track_major hv hb (x:=branchCost c) (f:=h.track d w m)
    (fun u hu hl => h.track_tail hr he hu
      ((mul_le_mul_of_nonneg_left hl hp.le).trans ht) d m w)
  have hu : v ≤ ((c.k:ℝ)+3)/2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [ht,h.sd_bound hr]
  have hc : (v-10)*branchCost c ≤ 5/10^14 := by
    rw [branchCost,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hu]
  rw [trackCost]
  linarith only [hh,hc]

def trackGate (c : Center) (z x : ℝ) :=
  max 10 (min (trackEnd c z x) (2*waveSD c z x/c.p))

theorem SaddlePoint.track_gate (h : SaddlePoint c z x) (hr : CoreScope c z x) :
    10 ≤ trackGate c z x ∧ trackGate c z x ≤ trackEnd c z x := by
  exact ⟨le_max_left _ _,max_le (by linarith only [h.track_lower hr]) (min_le_left _ _)⟩

theorem SaddlePoint.track_first (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z) (d : ArcSide) (m : WaveMode) (w : WavePart) :
    |∫ u in (10:ℝ)..trackGate c z x, h.track d w m u| ≤ trackCost (trackRatio c z x) := by
  rcases (h.track_gate (h.core_scope hr)).1.eq_or_lt with hv|hv
  · rw [← hv,intervalIntegral.integral_same,abs_zero]
    exact (track_cost_pos h.track_ratio_pos.le).le
  apply h.track_outer hr he hv.le
  rw [mul_comm,← le_div_iff₀ (Nat.cast_pos.mpr c.hp)]
  rw [trackGate,lt_max_iff] at hv
  rw [trackGate,max_eq_right (hv.resolve_left (lt_irrefl _)).le]
  exact min_le_right _ _

end Patterns.Weighted.AxisFlow
