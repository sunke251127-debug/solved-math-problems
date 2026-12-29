import Patterns.AxisFlowBellRatio

/-!
# The phase and the coefficient at the edge

The number of extra geometric factors is zero,
one or two. Their contribution to the error is
bounded before multiplication by the main power.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def bellFactor (c : Center) (z x t : ℝ) (A B : ℂ) :=
  phaseFree x t^frameExtra c*frameClock c.p x z t*bellFront c z x t A B

theorem bell_product_near (hx : ‖X‖ ≤ 1) (hy : ‖X-1‖ ≤ x) (hv : ‖Y-1‖ ≤ v) :
    ‖X*Y-1‖ ≤ x+v := by
  have hh := norm_add_le (X-1) (X*(Y-1))
  rw [show X-1+X*(Y-1)=X*Y-1 by ring,norm_mul] at hh
  exact hh.trans (add_le_add hy ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hv))

theorem bell_extra (hn : n ≤ 2) (ha : ‖A‖ ≤ 1) (hb : ‖A-1‖ ≤ x) :
    ‖A^n-1‖ ≤ 2*x := by
  have hx := (norm_nonneg _).trans hb
  interval_cases n
  · simp only [pow_zero,sub_self,norm_zero]
    positivity
  · rw [pow_one]
    linarith only [hb,hx]
  rw [sq,two_mul]
  exact bell_product_near ha hb hb

variable {h : SaddlePoint c z x}

theorem BellWindow.front (b : BellWindow h t A B) :
    ‖bellFront c z x t A B-(bellHeight (Density.share c.p x z):ℂ)‖ ≤ 4*((c.p:ℝ)*t) := by
  obtain ⟨hx,hu⟩ := h.center.1
  have hh := b.physical.near (show 0 < c.p from c.hp) hx hu h.weight b.sector
  rw [abs_of_nonneg b.pos] at hh
  obtain ⟨ha,hb⟩ := h.height_range
  have ht := b.pos
  exact bell_ratio (wave_root_pos (show 0 < c.p from c.hp) hx hu h.weight) h.frame_edge
    (by linarith only [ha]) hb (by positivity) h.height_gap h.height_edge
    (h.separated b.range.2.1 b.absolute b.pair) hh.1 hh.2

theorem BellWindow.factor (b : BellWindow h t A B) :
    ‖bellFactor c z x t A B-(bellHeight (Density.share c.p x z):ℂ)‖ ≤ 7*((c.p:ℝ)*t) := by
  let X := phaseFree x t^frameExtra c*frameClock c.p x z t
  let Q := bellHeight (Density.share c.p x z)
  have hf := pow_le_one₀ (norm_nonneg _) b.free.1 (n:=frameExtra c)
  rw [← norm_pow] at hf
  have hx : ‖X‖ ≤ 1 := by
    rw [show X=phaseFree x t^frameExtra c*frameClock c.p x z t by rfl,norm_mul,
      frame_clock_norm,mul_one]
    exact hf
  have hl : ‖X-1‖ ≤ 2*((c.p:ℝ)*t)+(c.p:ℝ)*t :=
    bell_product_near hf (bell_extra (frame_extra c).1 b.free.1 b.free.2) b.clock
  have ht : ‖(Q:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg (by unfold Q; linarith only [h.height_range.1] : 0 ≤ Q)]
    exact h.height_range.2
  have hh := norm_add_le (X*(bellFront c z x t A B-Q)) ((Q:ℂ)*(X-1))
  rw [show X*(bellFront c z x t A B-Q)+(Q:ℂ)*(X-1) =
    bellFactor c z x t A B-Q by unfold bellFactor; dsimp [X]; ring,
    norm_mul X _,norm_mul (Q:ℂ) (X-1)] at hh
  apply hh.trans
  apply (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hx)
    (mul_le_of_le_one_left (norm_nonneg _) ht)).trans
  change ‖bellFront c z x t A B-(bellHeight (Density.share c.p x z):ℂ)‖+‖X-1‖ ≤ _
  linarith only [hl,b.front]

end Patterns.Weighted.AxisFlow
