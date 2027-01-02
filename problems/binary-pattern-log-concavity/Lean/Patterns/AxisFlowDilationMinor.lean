import Patterns.AxisFlowDilationContact

/-!
# A product bound expressed by two score differences

The first difference controls the right side and the
second difference appears linearly on the left. The
weight of the second difference is never negative.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n i k t : ℕ} {c : Center} {z x y : ℝ}

theorem factor_nonnegative {f q : ℕ → ℝ}
    (hl : 0 ≤ f (k-1)) (hr : 0 ≤ f (k+1))
    (ha : 0 ≤ q (k-1)) (hb : 0 ≤ q k) (hc : 0 ≤ q (k+1)) :
    0 ≤ factorAt k f q :=
  add_nonneg (add_nonneg (mul_nonneg hl ha) (mul_nonneg hr hc))
    (mul_nonneg hb (add_nonneg hl hr))

theorem bend_minor {f q g : ℕ → ℝ}
    (hl : 0 ≤ f (k-1)) (hr : 0 ≤ f (k+1)) (h : q (k-1)*q (k+1) ≤ q k^2)
    (ha : f (k-1)*q (k-1) = g (k-1)) (hb : f k*q k = g k)
    (hc : f (k+1)*q (k+1) = g (k+1)) :
    factorAt k f q * (bendAt k g - q k*bendAt k f) ≤
      spanAt k g^2-q k^2*spanAt k f^2 := by
  have he : bendAt k g - q k*bendAt k f =
      f (k-1)*q (k-1)+f (k+1)*q (k+1)-q k*(f (k-1)+f (k+1)) := by
    rw [bendAt,bendAt,← ha,← hb,← hc]
    ring
  rw [he,spanAt,spanAt,← ha,← hc]
  exact scaled_minor hl hr h

theorem added_term (k : ℕ) (f g : ℕ → ℝ) (a : ℝ) :
    bendAt k (fun i => f i+a+g i) = bendAt k f+bendAt k g ∧
    spanAt k (fun i => f i+a+g i) = spanAt k f+spanAt k g := by
  unfold bendAt spanAt
  constructor <;> ring

theorem balance_changes (c : Center) (z : ℝ) :
    bendAt c.k (balanceAt c z) = -((c.p:ℝ)*bend c z) ∧
    spanAt c.k (balanceAt c z) = -((c.p:ℝ)*meanSpan c z) := by
  unfold bendAt spanAt balanceAt bend meanSpan
  constructor <;> ring

theorem space_changes (c : Center) (z : ℝ) :
    bendAt c.k (spaceAt c z) = -(((c.p:ℝ)-2)*bend c z) ∧
    spanAt c.k (spaceAt c z) = 4-((c.p:ℝ)-2)*meanSpan c z := by
  obtain ⟨hl,hr⟩ := required_neighbors c
  unfold bendAt spanAt spaceAt bend meanSpan
  rw [hl,hr]
  constructor <;> ring

end Patterns.Weighted.AxisFlow
