import Patterns.AxisFlowWavePart

/-!
# The three adjacent scores at one root

Write the moving step as the chosen positive
scale times a complex number Y. The symmetric
coordinate then starts with a squared difference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem WavePart.at_term (w : WavePart) (c : Center) (ha : 0 < u) (t : ℝ)
    (X A H J : ℂ) :
    w.combine c u t (waveTerm c X A H J) =
      (u:ℂ)*wavePower c (c.k-1) X A*w.form t (waveG X*A/u) H J := by
  have hu : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h₁ := wave_power_next c (c.k-1) X A
  rw [Nat.sub_add_cancel c.hk] at h₁
  let C := (u:ℂ)*wavePower c (c.k-1) X A
  let Y := waveG X*A/(u:ℂ)
  have hl : (u:ℂ)*waveTerm c X A H J (c.k-1) = C*(H-J) := by
    rw [waveTerm,Nat.cast_sub c.hk,Nat.cast_one]
    unfold C
    ring
  have hm : waveTerm c X A H J c.k = C*Y*H := by
    rw [waveTerm,h₁]
    unfold C Y
    field_simp <;> ring
  have hr : waveTerm c X A H J (c.k+1)/u = C*Y^2*(H+J) := by
    rw [waveTerm,wave_power_next,h₁,Nat.cast_add,Nat.cast_one]
    unfold C Y
    field_simp <;> ring
  rw [combine,hl,hm,hr,factor]

def WavePart.contribution (w : WavePart) (m : WaveMode) (d : ArcSide)
    (c : Center) (z x : ℝ) (X D A : ℂ) :=
  (Density.base c.p z x:ℂ)*wavePower c (c.k-1) X A*
    w.form (saddleScale c) (waveG X*A/Density.base c.p z x)
      (m.level d c z x X D A) (m.step c x X D A)

end Patterns.Weighted.AxisFlow
