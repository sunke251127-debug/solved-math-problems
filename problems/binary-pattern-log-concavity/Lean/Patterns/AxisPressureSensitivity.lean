import Patterns.AxisPressureDescent

/-!
# A finite bound on motion of the maximizing score

Only the lower mode must have reached the prescribed cutoff.
At a tie the bound allows any choice of modes. No estimate on
the gap is required to the left of the cutoff.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure

variable {f : ℕ → ℝ} {K s r t : ℕ} {D B C : ℝ}

def Solid (f : ℕ → ℝ) : Prop := ∀ i j, i ≤ j → 0 < f j → 0 < f i

def Wins (f : ℕ → ℝ) (B : ℝ) (r : ℕ) : Prop :=
  0 < f r ∧ ∀ i, f i * (B⁻¹)^i ≤ f r * (B⁻¹)^r

theorem Wins.upper (h : Wins f B s) (hb : 0 < B) : forward f s ≤ B := by
  have hh := h.2 (s+1)
  rw [pow_succ,← mul_assoc,mul_right_comm] at hh
  have he := (le_of_mul_le_mul_right hh (pow_pos (inv_pos.mpr hb) _))
  rw [← div_eq_mul_inv,div_le_iff₀ hb] at he
  exact (div_le_iff₀' h.1).mpr he

theorem Wins.lower (h : Wins f B (t+1)) (hs : Solid f) (hb : 0 < B) :
    B ≤ forward f t := by
  have hh := h.2 t
  rw [pow_succ,← mul_assoc,mul_right_comm] at hh
  have he := (le_of_mul_le_mul_right hh (pow_pos (inv_pos.mpr hb) _))
  rw [← div_eq_mul_inv,le_div_iff₀ hb] at he
  exact (le_div_iff₀' (hs t _ (Nat.le_succ t) h.1)).mpr he

theorem sensitivity (hd : 0 < D) (hb : 0 < B) (hbc : B ≤ C)
    (ha : Accepts K D f) (hf : Solid f) (hr : Wins f B r) (hs : Wins f C s) (hk : K ≤ s+1) :
    D*B*((r:ℝ)-s-1) ≤ (r:ℝ)*(C-B) := by
  rcases le_or_gt r s with h|h
  · apply le_trans _ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hbc))
    have hl : (r:ℝ) ≤ s := by exact_mod_cast h
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  obtain ⟨t,rfl⟩ : ∃ t, r=t+1 := ⟨r-1,by omega⟩
  have hh (i : ℕ) (hi : s ≤ i) (hit : i < t) :
      0 < forward f i ∧ D * forward f i ≤ ((i:ℝ)+2) * (forward f i - forward f (i+1)) := by
    have h₁ := hf i (t+1) (by omega) hr.1
    have h₂ := hf (i+1) (t+1) (by omega) hr.1
    exact ⟨div_pos h₂ h₁,ratio_step ha (by omega) h₁ h₂⟩
  have he := hr.lower hf hb
  have hm := (descend hd (show s ≤ t by omega) (Nat.lt_succ_self t) hh he).2
  have hu := hs.upper (hb.trans_le hbc)
  rw [show ((t+1:ℕ):ℝ)-s-1=(t:ℝ)-s by push_cast; ring]
  exact hm.trans (mul_le_mul_of_nonneg_left (sub_le_sub hu he) (by positivity))

end Patterns.Weighted.AxisPressure
