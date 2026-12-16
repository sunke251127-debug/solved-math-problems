import Patterns.WeightedLimit

/-! Deterministic estimates for the falling product in the long-row argument.
The error has an exact one-step recursion. No series truncation is used. -/

noncomputable section
namespace Patterns.Weighted.RunProcess

def W (b : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | s+1, x => W b s x * (1-(x+s)*b)

variable {b x y : ℝ}

theorem W_bounds (s : ℕ) (hb : 0 ≤ b) (hx : 0 ≤ x) (h : (x+s)*b ≤ 1) :
    (0 ≤ W b s x ∧ W b s x ≤ 1) ∧
    1 - s*(x+((s:ℝ)-1)/2)*b ≤ W b s x := by
  induction s with
  | zero => simp [W]
  | succ s ih =>
    push_cast at h ⊢
    have he : (x+s)*b ≤ 1 := by linarith only [h, hb]
    obtain ⟨⟨h0, h1⟩, h2⟩ := ih he
    have hh : 0 ≤ (x+s)*b := by positivity
    rw [W]
    refine ⟨⟨mul_nonneg h0 (by linarith), ?_⟩, ?_⟩
    · exact (mul_le_of_le_one_right h0 (by linarith only [hh])).trans h1
    · have ht := mul_le_of_le_one_left hh h1
      linarith only [ht, h2]

theorem W_order (s : ℕ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hxy : x ≤ y) (h : (y+s)*b ≤ 1) :
    0 ≤ W b s x - W b s y ∧ W b s x - W b s y ≤ s*b*(y-x) := by
  induction s with
  | zero => simp [W]
  | succ s ih =>
    push_cast at h ⊢
    have he : (y+s)*b ≤ 1 := by linarith only [h, hb]
    obtain ⟨h0, h1⟩ := ih he
    obtain ⟨⟨h2, h3⟩, _⟩ := W_bounds s hb (hx.trans hxy) he
    have h4 := mul_le_mul_of_nonneg_right (add_le_add_left hxy (s : ℝ)) hb
    have h5 := mul_nonneg h0 (sub_nonneg.mpr (show (x+s)*b ≤ 1 by linarith))
    have h6 := mul_le_of_le_one_right h0 (show 1-(x+s)*b ≤ 1 by
      have : 0 ≤ (x+s)*b := by positivity
      linarith)
    have h7 := mul_nonneg hb (sub_nonneg.mpr hxy)
    have h8 := mul_nonneg h2 h7
    have h9 := mul_le_of_le_one_left h7 h3
    rw [W, W]
    constructor <;> linarith only [h1,h5,h6,h8,h9]

def rem (b : ℝ) (s : ℕ) (x d : ℝ) : ℝ :=
  W b (s+1) (x+d) - W b s x * (1-(x+(s+1)*d+s)*b)

theorem rem_step (b : ℝ) (s : ℕ) (x d : ℝ) :
    rem b (s+1) x d = (1-(x+d+(s+1))*b) * rem b s x d +
      W b s x * (s+1) * d*(d+1)*b^2 := by
  unfold rem
  rw [W, show W b (s+1) x = W b s x * (1-(x+s)*b) by rw [W]]
  push_cast
  ring

private theorem rem_aux (u a B : ℝ) (s : ℕ) (hu : 0 ≤ u) (ha : 1/2 ≤ a)
    (hB : 0 ≤ B) :
    u * ((s:ℝ)+1) * B ≤ u*a*(2*(s+1))*B := by
  have hs : (0:ℝ) ≤ (s:ℝ)+1 := by positivity
  have := mul_le_mul_of_nonneg_left ha (mul_nonneg (mul_nonneg hu hs) hB)
  linarith only [this]

theorem rem_bounds (s : ℕ) {d : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hd : 0 ≤ d)
    (hs : (x+s-1)*b ≤ 1/2) (hn : (x+d+s)*b ≤ 1) :
    0 ≤ rem b s x d ∧ rem b s x d ≤ W b s x * s * (s+1) * (d*(d+1)*b^2) := by
  induction s with
  | zero => simp [rem, W]
  | succ s ih =>
    push_cast at hs hn ⊢
    have hx' : (x+s)*b ≤ 1/2 := by linarith only [hs]
    obtain ⟨h0,h1⟩ := ih (by linarith only [hx',hb]) (by linarith only [hn,hb])
    have a : 0 ≤ 1-(x+d+(s+1))*b := by linarith only [hn]
    have c : 1-(x+d+(s+1))*b ≤ 1-(x+s)*b := by
      linarith only [hb, mul_nonneg hd hb]
    have h2 := (W_bounds s hb hx (by linarith only [hx'])).1.1
    have hh : 0 ≤ d*(d+1)*b^2 := by positivity
    have hu := (mul_le_mul_of_nonneg_right c h0).trans
      (mul_le_mul_of_nonneg_left h1 (by linarith only [a,c]))
    have hv := rem_aux (W b s x) (1-(x+s)*b) (d*(d+1)*b^2) s h2
      (by linarith only [hx']) hh
    rw [rem_step, W]
    constructor
    · exact add_nonneg (mul_nonneg a h0) (by positivity)
    · linarith only [hu,hv]

end Patterns.Weighted.RunProcess
