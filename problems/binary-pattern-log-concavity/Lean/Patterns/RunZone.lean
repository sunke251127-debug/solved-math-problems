import Patterns.RunProduct
import Patterns.RunVariance

/-! Size conditions for one consecutive ratio. The product itself can
be small on some paths. Its expectation is at least one half. -/

noncomputable section
namespace Patterns.Weighted.RunProcess
variable (w : RunProcess)

def Y (b : ℝ) (j s : ℕ) := w.E j fun x _ => W b s x

structure Zone (b : ℝ) (j s : ℕ) : Prop where
  pos : 0 < b
  index : j ≤ s+1
  size : 2*w.p*s*(s+1)*b ≤ (1:ℝ)
  base : 4*w.p*b ≤ (1:ℝ)

variable {w : RunProcess} {b : ℝ} {j s : ℕ}

theorem Zone.prev (c : w.Zone b (j+1) (s+1)) : w.Zone b j s := by
  have hj := c.index
  have h := c.size
  push_cast at h
  refine ⟨c.pos, by omega, ?_, c.base⟩
  have hp : 0 < b := c.pos
  linarith only [h, show 0 ≤ (w.p:ℝ)*((s:ℝ)+1)*b by positivity]

theorem Zone.half (c : w.Zone b j s) {x : ℝ} (hx : x ≤ j*(w.p:ℝ)) :
    (x+s-1)*b ≤ 1/2 := by
  have hj : (j:ℝ) ≤ (s:ℝ)+1 := by exact_mod_cast c.index
  have h := hx.trans (mul_le_mul_of_nonneg_right hj w.p_pos.le)
  by_cases hs : s = 0
  · subst s
    push_cast at h ⊢
    have he : x+0-1 ≤ 2*w.p := by linarith only [h,w.p_pos]
    linarith only [mul_le_mul_of_nonneg_right he c.pos.le, c.base]
  · have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
    have he : x+s-1 ≤ (w.p:ℝ)*s*(s+1) := by
      have hu : 1 ≤ (w.p:ℝ)*(s+1) := by nlinarith [w.p_bound]
      linarith only [h, mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hu)]
    linarith only [mul_le_mul_of_nonneg_right he c.pos.le, c.size]

theorem Zone.full (c : w.Zone b j s) {x : ℝ} (hx : x ≤ j*(w.p:ℝ)) {d : ℝ}
    (hd : d ≤ w.p) : (x+d+s)*b ≤ 1 := by
  have h : d+1 ≤ 2*w.p := by linarith only [hd,w.p_bound]
  linarith only [c.half hx, mul_le_mul_of_nonneg_right h c.pos.le, c.base]

theorem Zone.cap (c : w.Zone b j s) {x : ℝ} (hx : x ≤ j*(w.p:ℝ)) :
    (x+s)*b ≤ 1 := by
  simpa using c.full hx w.p_pos.le

theorem Zone.lower (c : w.Zone b j s) : 1/2 ≤ w.Y b j s := by
  let g (x _ : ℕ) := 1 - (s:ℝ)*b*((x:ℝ)+((s:ℝ)-1)/2)
  have h : w.E j g ≤ w.Y b j s := by
    refine w.E_mono j ?_
    intro x d hx _
    have hh := (W_bounds s c.pos.le (Nat.cast_nonneg (α:=ℝ) x)
      (c.cap (by exact_mod_cast hx))).2
    unfold g
    linarith only [hh]
  have ht : w.total j + ((s:ℝ)-1)/2 ≤ (s+1)*(w.p:ℝ) := by
    have hj : (j:ℝ) ≤ (s:ℝ)+1 := by exact_mod_cast c.index
    have hu := mul_le_mul_of_nonneg_right hj
      (show 0 ≤ (w.p:ℝ)+1 by positivity)
    linarith only [w.total_bound j, hu,
      mul_le_mul_of_nonneg_right w.p_bound (Nat.cast_nonneg (α:=ℝ) s), w.p_pos]
  apply le_trans _ h
  unfold g
  rw [w.E_sub, w.E_const, w.E_mul, w.E_add, w.E_const]
  change (1:ℝ)/2 ≤ 1 - s*b*(w.total j + ((s:ℝ)-1)/2)
  have hu := mul_le_mul_of_nonneg_left ht (mul_nonneg (Nat.cast_nonneg s) c.pos.le)
  linarith only [hu,c.size]

theorem Zone.order (c : w.Zone b j s) :
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ j*(w.p:ℝ) →
      0 ≤ W b s x - W b s y ∧ W b s x - W b s y ≤ s*b*(y-x) :=
  fun _ _ hx hxy hy => W_order s c.pos.le hx hxy (c.cap hy)

theorem Zone.lip (c : w.Zone b j s) : w.slope j (s*b) (W b s) := by
  intro x y hx hx' hy hy'
  rcases le_total x y with h|h
  · obtain ⟨h0,h1⟩ := c.order _ _ hx h hy'
    rw [abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1
  · obtain ⟨h0,h1⟩ := c.order _ _ hy h hx'
    rw [abs_sub_comm, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1

end Patterns.Weighted.RunProcess
