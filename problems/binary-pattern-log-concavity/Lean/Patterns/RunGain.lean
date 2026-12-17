import Patterns.RunLong

/-! Explicit relative correction to the limiting gap. -/

noncomputable section
namespace Patterns.Weighted.RunProcess

variable (w : RunProcess)

def quotient (b : ℝ) (j s : ℕ) :=
  w.Y b (j+1) (s+1) / w.Y b j s

def relative (b : ℝ) (j s : ℕ) :=
  1 - w.quotient b (j+1) (s+1) / w.quotient b j s

def first (j s : ℕ) := w.drift (j+1) (s+1) - w.drift j s

def budget (s : ℕ) : ℝ := ((s:ℝ)+1)*(s+2)*(2*(w.p:ℝ)^2+w.p)

variable {w : RunProcess} {b : ℝ} {j s : ℕ}

theorem Zone.decreasing (c : w.Zone b j s) : w.Y b (j+1) (s+1) ≤ w.Y b j s := by
  unfold Y
  rw [w.before_next]
  apply w.E_mono
  intro x d hx hd
  dsimp only
  push_cast
  have h := c.full (by exact_mod_cast hx : (x:ℝ) ≤ j*(w.p:ℝ))
    (by exact_mod_cast hd : (d:ℝ) ≤ w.p)
  have hg := (W_bounds s c.pos.le (by positivity) h).1.1
  have hm := (W_order s c.pos.le (Nat.cast_nonneg (α:=ℝ) x)
    (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) d)) h).1
  rw [W]
  exact (mul_le_of_le_one_right hg (sub_le_self _ (by have := c.pos; positivity))).trans
    (sub_nonneg.mp hm)

theorem Zone.difference (c : w.Zone b (j+1) (s+1)) :
    w.first j s * b - w.budget s * b^2 ≤
      w.quotient b j s - w.quotient b (j+1) (s+1) ∧
    w.quotient b j s - w.quotient b (j+1) (s+1) ≤
      w.first j s * b + w.budget s * b^2 := by
  obtain ⟨l,h⟩ := c.ratios
  push_cast at l h
  have hm : (s:ℝ)*(s+1) ≤ (s+1:ℝ)*(s+1+1) := by nlinarith [Nat.cast_nonneg (α:=ℝ) s]
  have h1 := mul_le_mul_of_nonneg_right hm (show 0 ≤ (w.p:ℝ)^2*b^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ (7*(w.p:ℝ)^2/8+w.p*(w.p+1))*b^2 by positivity)
  unfold quotient first budget
  constructor
  · linarith only [c.prev.ratios.1,h,h1]
  · linarith only [l,c.prev.ratios.2,h2]

theorem Zone.correction (c : w.Zone b (j+1) (s+1)) (hs : s ≤ j+1) :
    b/2 ≤ w.first j s*b - w.budget s*b^2 ∧
    w.first j s*b - w.budget s*b^2 ≤ w.relative b j s := by
  have h := c.size
  push_cast at h
  have hb := c.pos
  have hp := w.p_pos
  have ha := mul_le_mul_of_nonneg_right h
    (show 0 ≤ b*((w.p:ℝ)+1/2) by positivity)
  have he : b/2 ≤ w.first j s*b - w.budget s*b^2 := by
    unfold first budget
    linarith only [ha,mul_le_mul_of_nonneg_right (w.drift_gain j s hs) hb.le]
  have hq : 0 < w.quotient b j s :=
    div_pos (by linarith [c.lower]) (by linarith [c.prev.lower])
  have hu : w.quotient b j s ≤ 1 :=
    (div_le_one (by linarith [c.prev.lower])).mpr c.prev.decreasing
  refine ⟨he,?_⟩
  unfold relative
  rw [le_sub_comm, div_le_iff₀ hq]
  have hpos : 0 ≤ w.first j s*b - w.budget s*b^2 := by linarith only [he,hb]
  linarith only [c.difference.1,mul_le_of_le_one_right hpos hu]

end Patterns.Weighted.RunProcess
