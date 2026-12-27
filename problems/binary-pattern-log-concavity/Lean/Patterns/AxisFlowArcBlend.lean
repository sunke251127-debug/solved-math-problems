import Patterns.AxisFlowArcBlocks

/-!
# Combining waves before integration

Linear combinations may be formed in the integrand.
This makes the two score differences available before
any rounding of the individual coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X : ℂ}

variable (A : ArcPanel)

def arcBlend (f g h : ℂ → ℂ) (a b d : ℝ) (X : ℂ) :=
  (a:ℂ)*f X+(b:ℂ)*g X+(d:ℂ)*h X

theorem arc_blend {f g h : ℕ → ℝ} {F G H : ℂ → ℂ} (hf : ArcSeries f F)
    (hg : ArcSeries g G) (hh : ArcSeries h H) (x u v : ℝ) :
    ArcSeries (fun n => x*f n+u*g n+v*h n) (arcBlend F G H x u v) :=
  ((hf.scale x).add (hg.scale u)).add (hh.scale v)

def ArcPanel.extract (c : Center) (z : ℝ) (F : ℂ → ℂ) :=
  (arcScan A.radius c.n F / arcScan A.radius c.n (arcWords c c.k z)).re

theorem ArcPanel.extract_series {f : ℕ → ℝ} {F : ℂ → ℂ} (h : ArcSeries f F)
    (c : Center) (hz : 0 ≤ z) :
    A.extract c z F = f c.n/c.row z c.k := by
  have hr : (A.radius:ℂ)^c.n ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr A.radius_pos.ne')
  rw [ArcPanel.extract,h.scan A.radius_pos A.radius_lt,
    arc_count c c.k A.radius_pos A.radius_lt hz,mul_div_mul_right _ _ hr,
    ← Complex.ofReal_div,Complex.ofReal_re]

theorem ArcPanel.extract_blend {f g h : ℕ → ℝ} {F G H : ℂ → ℂ}
    (hf : ArcSeries f F) (hg : ArcSeries g G) (hh : ArcSeries h H)
    (c : Center) (hz : 0 ≤ z) (x u v : ℝ) :
    A.extract c z (arcBlend F G H x u v) =
      x*A.extract c z F+u*A.extract c z G+v*A.extract c z H := by
  rw [A.extract_series (arc_blend hf hg hh x u v) c hz,A.extract_series hf c hz,
    A.extract_series hg c hz,A.extract_series hh c hz]
  ring

end Patterns.Weighted.AxisFlow
