import Patterns.AxisFlowWaveIntegral

/-!
# Clearing the mass in a gap and a slope

The gap uses a homogeneous quadratic. The
slope uses a homogeneous quartic. No division
by an integral is needed to test their signs.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g L : ℝ} {X : ℂ} {f F : ArcTriple}

def ArcTriple.times (u : ℝ) (f : ArcTriple) : ArcTriple :=
  ⟨u*f.mid,u*f.curv,u*f.skew⟩

theorem ArcTriple.times_pair (f g : ArcTriple) (u t : ℝ) :
    (f.times u).pair (g.times u) t = u^2*f.pair g t := by
  simp only [pair,times]
  ring

theorem ArcTriple.times_read (f : ArcTriple) (u : ℝ) (w : WavePart) :
    w.read (f.times u) = u*w.read f := by cases w <;> rfl

def coreQuartic (k : ℕ) (t v : ℝ) (f g h : ArcTriple) :=
  ((k:ℝ)+1)/t^2*(2*f.mid*(h.mid*f.pair f t-f.mid*f.pair h t) -
    v*(f.mid^2*g.pair g t-g.mid^2*f.pair f t))

theorem score_times (k : ℕ) (t u : ℝ) (f : ArcTriple) :
    arcScore k t (f.times u) = u^2*arcScore k t f := by
  rw [arcScore,arcScore,ArcTriple.times_pair]
  ring

theorem quartic_times (k : ℕ) (t v u : ℝ) (f g h : ArcTriple) (hc : f.mid = 1) :
    coreQuartic k t v (f.times u) (g.times u) (h.times u) =
      u^4*arcSlope k t v f g h := by
  rw [coreQuartic,arcSlope]
  simp only [ArcTriple.times_pair]
  change ((k:ℝ)+1)/t^2*(2*(u*f.mid)*
      (u*h.mid*(u^2*f.pair f t)-u*f.mid*(u^2*f.pair h t))-
      v*((u*f.mid)^2*(u^2*g.pair g t)-(u*g.mid)^2*(u^2*f.pair f t))) = _
  rw [hc]
  ring

end Patterns.Weighted.AxisFlow
