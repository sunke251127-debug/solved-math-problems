import Patterns.AxisFlowArcPanel

/-!
# Extracting the three observables

The common power of the radius cancels exactly.
Each integral now determines one real entry of the
three-row comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X : ℂ}

variable (A : ArcPanel)

theorem ArcPanel.read_rule {f : ℕ → ℝ} {F : ℂ → ℂ} (h : ArcSeries f F)
    (hz : 0 ≤ z) (i : ℕ) (he : f c.n = c.row z i*u) :
    A.reading c z i F = A.val c z i*u := by
  have hr : (A.radius:ℂ)^c.n ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr A.radius_pos.ne')
  rw [ArcPanel.reading,h.scan A.radius_pos A.radius_lt,
    arc_count c c.k A.radius_pos A.radius_lt hz,mul_div_mul_right _ _ hr,he,
    ← Complex.ofReal_div,Complex.ofReal_re,ArcPanel.val]
  ring

theorem ArcPanel.read_val (c : Center) (i : ℕ) (hz : 0 ≤ z) :
    A.reading c z i (arcWords c i z) = A.val c z i := by
  simpa only [mul_one] using A.read_rule (u:=1) (c:=c) (arc_words c i z) hz i
    ((original c i hz).trans (mul_one _).symm)

def ArcPanel.diffCoeff (c : Center) (z : ℝ) (i n : ℕ) :=
  A.amplify*(arcMoved A.dir A.radius c i z n-atLength main c n i z)

theorem ArcPanel.diff_series (c : Center) (hi : 1 ≤ i) (z : ℝ) :
    ArcSeries (A.diffCoeff c z i) (A.diffWave c z i) :=
  ((arc_move A.dir A.radius c hi z).sub (arc_words c i z)).scale A.amplify

theorem ArcPanel.diff_coeff (hn : 2 ≤ c.n) (hz : 0 ≤ z) (hr : 0 < c.row z i) :
    A.diffCoeff c z i c.n = c.row z i*A.delta c z i := by
  rw [ArcPanel.diffCoeff,arc_moved _ _ hn i hz,original c i hz,ArcPanel.delta,lengthRatio]
  field_simp
  <;> ring

theorem ArcPanel.read_change (hn : 2 ≤ c.n) (hi : 1 ≤ i) (hz : 0 ≤ z)
    (hr : 0 < c.row z i) :
    A.reading c z i (A.diffWave c z i) = A.change c z i :=
  A.read_rule (A.diff_series c hi z) hz i (A.diff_coeff hn hz hr)

end Patterns.Weighted.AxisFlow
