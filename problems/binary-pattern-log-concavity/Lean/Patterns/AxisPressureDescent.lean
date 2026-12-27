import Patterns.AxisPressureMode

/-!
# Summing the ratio loss forced by the finite gaps

Let R be the ratio to the next score. Each accepted gap
bounds the drop in R. On an interval ending just before the
upper mode all ratios are at least the last one.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure

variable {K k s t r : ℕ} {D B : ℝ}

def forward (f : ℕ → ℝ) (k : ℕ) := f (k+1) / f k

def Accepts (K : ℕ) (D : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ k, K ≤ k+1 → 0 < f (k+1) →
    D ≤ ((k:ℝ)+2) * (1 - f k * f (k+2) / f (k+1)^2)

theorem ratio_step {f : ℕ → ℝ} (h : Accepts K D f) (hk : K ≤ k+1)
    (ha : 0 < f k) (hb : 0 < f (k+1)) :
    D * forward f k ≤ ((k:ℝ)+2) * (forward f k - forward f (k+1)) := by
  have ht := mul_le_mul_of_nonneg_right (h k hk hb) (div_pos hb ha).le
  apply ht.trans
  apply le_of_eq
  unfold forward
  field_simp
  <;> ring

theorem descend {F : ℕ → ℝ} (hd : 0 < D) (hst : s ≤ t) (htr : t < r)
    (h : ∀ i, s ≤ i → i < t → 0 < F i ∧
      D * F i ≤ ((i:ℝ)+2) * (F i - F (i+1))) (he : B ≤ F t) :
    B ≤ F s ∧ D*B*((t:ℝ)-s) ≤ (r:ℝ)*(F s-F t) := by
  induction t, hst using Nat.le_induction with
  | base => exact ⟨he,by simp⟩
  | succ t hst ih =>
    obtain ⟨hf,ht⟩ := h t hst (Nat.lt_succ_self _)
    have hv := pos_of_mul_pos_right ((mul_pos hd hf).trans_le ht) (by positivity)
    have hm := he.trans (sub_pos.mp hv).le
    obtain ⟨h₁,h₂⟩ := ih (by omega) (fun i hi hi' => h i hi (by omega)) hm
    have hu : (t:ℝ)+2 ≤ r := by exact_mod_cast (show t+2 ≤ r by omega)
    have hw := (mul_le_mul_of_nonneg_left hm hd.le).trans
      (ht.trans (mul_le_mul_of_nonneg_right hu hv.le))
    refine ⟨h₁,?_⟩
    rw [Nat.cast_succ]
    linarith only [h₂,hw]

end Patterns.Weighted.AxisPressure
