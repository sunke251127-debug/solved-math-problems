import Patterns.ConvProfilePair
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Factorial powers at the two ends of the support. The exponents may
differ. Concavity of real powers supplies the monotone distance laws. -/

noncomputable section
namespace Patterns.Conv

def powerDeficit (α x : ℝ) := x * (1-(1-1/x)^α)

variable {α β x y s t M N : ℝ} {a b : ℕ → ℝ}

private theorem base_range (hx : 1 ≤ x) : 0 ≤ 1-1/x ∧ 1-1/x ≤ (1:ℝ) := by
  have hp : 0 < x := by linarith
  exact ⟨sub_nonneg.mpr (by rw [div_le_iff₀ hp]; linarith),
    sub_le_self _ (one_div_nonneg.mpr hp.le)⟩

theorem powerDeficit_anti (hα : 0 ≤ α) (hα' : α ≤ 1) (hx : 1 ≤ x) (hxy : x ≤ y) :
    powerDeficit α y ≤ powerDeficit α x := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := hx'.trans_le hxy
  have hu : 0 ≤ x/y := div_nonneg hx'.le hy'.le
  have hv : 0 ≤ 1-x/y := sub_nonneg.mpr (by rw [div_le_iff₀ hy']; linarith)
  have h := (Real.concaveOn_rpow hα hα').2
    (Set.mem_Ici.mpr (base_range hx).1) (Set.mem_Ici.mpr (zero_le_one : (0:ℝ) ≤ 1))
    hu hv (by ring)
  simp only [smul_eq_mul, Real.one_rpow] at h
  have he : x/y*(1-1/x)+(1-x/y)*1 = 1-1/y := by field_simp; ring
  rw [he] at h
  unfold powerDeficit
  have he' : x/y*y=x := div_mul_cancel₀ _ hy'.ne'
  have h₁ := mul_le_mul_of_nonneg_right h hy'.le
  have h₂ := congrArg (fun z : ℝ => z*(1-1/x)^α) he'
  dsimp only at h₂
  linarith only [h₁,he',h₂]

def powerLaw (α : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1) : DistanceLaw where
  value := powerDeficit α
  nonneg x hx := mul_nonneg (by linarith)
    (sub_nonneg.mpr (Real.rpow_le_one (base_range hx).1 (base_range hx).2 hα))
  one x hx := by
    have he := powerDeficit_anti hα hα' (le_refl 1) hx
    exact he.trans (by simp only [powerDeficit, one_div, inv_one, sub_self, one_mul]
                       linarith [Real.rpow_nonneg (le_refl (0:ℝ)) α])
  anti _ _ := powerDeficit_anti hα hα'

theorem powerLaw_factor (hα : 0 ≤ α) (hα' : α ≤ 1) (hx : 1 ≤ x) :
    (powerLaw α hα hα').factor x = (1-1/x)^α := by
  have hp : x ≠ 0 := by linarith
  change 1 - (x * (1-(1-1/x)^α)) / x = _
  rw [mul_div_cancel_left₀ _ hp, sub_sub_cancel]

/-- Ratio form of log-concavity after multiplying the ith entry by
(i!)^α ((M-i)!)^β when s=0 and M is a natural number. -/
structure Powers (α β s M : ℝ) (a : ℕ → ℝ) : Prop where
  shift : 0 ≤ s
  nn : ∀ i, 0 ≤ a i
  interval : IntervalRow a
  cap : ∀ i : ℕ, 0 < a i → (i:ℝ) ≤ M
  step : ∀ i : ℕ, 0 < a i → 0 < a (i+1) →
    a i*a (i+2) ≤ (1-1/((i:ℝ)+s+2))^α * (1-1/(M-i))^β * a (i+1)^2

theorem powers_iff (hα : 0 ≤ α) (hα' : α ≤ 1) (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    Powers α β s M a ↔ PairedLaw (powerLaw α hα hα') (powerLaw β hβ hβ') s M a := by
  have he (hs : 0 ≤ s) (cap : ∀ i : ℕ, 0 < a i → (i:ℝ) ≤ M)
      (i : ℕ) (hi : 0 < a (i+1)) :
      (powerLaw α hα hα').factor (i+s+2)*(powerLaw β hβ hβ').factor (M-i) =
        (1-1/((i:ℝ)+s+2))^α*(1-1/(M-i))^β := by
    have hh := cap _ hi
    push_cast at hh
    rw [powerLaw_factor hα hα' (by linarith [Nat.cast_nonneg (α := ℝ) i] : 1 ≤ (i:ℝ)+s+2),
      powerLaw_factor hβ hβ' (by linarith : 1 ≤ M-(i:ℝ))]
  constructor <;> intro h <;> refine ⟨h.shift,h.nn,h.interval,h.cap,?_⟩ <;> intro i hi hi'
  · rw [he h.shift h.cap i hi']
    exact h.step i hi hi'
  · rw [← he h.shift h.cap i hi']
    exact h.step i hi hi'

theorem Powers.convolve (ha : Powers α β s M a) (hb : Powers α β t N b)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    Powers α β (s+t) (M+N) (Patterns.Conv.convolve a b) := by
  rw [powers_iff hα hα' hβ hβ'] at ha hb ⊢
  exact ha.convolve hb

end Patterns.Conv
