import Patterns.AxisFlowDilationMinor

/-!
# A one-sided bound using the preceding length

The mass factor and the span are evaluated at the
original length. The shifted count in this bound is
allowed to vanish at one of the adjacent scores.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n i k t : ℕ} {c : Center} {z x y : ℝ}

def backFactor (c : Center) (z : ℝ) :=
  factorAt c.k (balanceAt c z) (backShift c z)

def backSpeed (c : Center) (z : ℝ) :=
  ((c.p:ℝ)-2)-(c.p:ℝ)*backShift c z c.k

def backSquare (c : Center) (z : ℝ) :=
  backShift c z c.k^2*((c.p:ℝ)*meanSpan c z)^2 -
    (4-((c.p:ℝ)-2)*meanSpan c z+spanAt c.k (backTerm c z))^2

theorem balance_nonnegative (hz : 0 < z) (hi : 0 < c.row z i) : 0 ≤ balanceAt c z i :=
  le_trans (by positivity : 0 ≤ (i:ℝ)+degreeShift c) (reserve_mean hz hi).1

theorem back_nonneg (hn : 2 ≤ c.n) (hz : 0 < z) (hs : Supported c z) :
    0 ≤ backFactor c z := by
  have ht (i : ℕ) : 0 ≤ backShift c z i :=
    lengthRatio_nn c (by omega : 1 ≤ c.n-1) i hz.le
  exact factor_nonnegative (f:=balanceAt c z) (q:=backShift c z)
    (balance_nonnegative hz hs.1) (balance_nonnegative hz hs.2.2) (ht _) (ht _) (ht _)

theorem back_bound {s : LocalAxis.Side} (h : Point P K s z c) (hz : 0 < z) :
    backSquare c z ≤
      backFactor c z * (backSpeed c z * bend c z-bendAt c.k (backTerm c z)) := by
  have hn := h.length
  obtain ⟨hl,hm,hr⟩ := h.rows
  have ht : backShift c z (c.k-1)*backShift c z (c.k+1) ≤ backShift c z c.k^2 :=
    ratio_minor h (by omega : c.n ≤ c.n-1+1)
  let g := fun i => spaceAt c z i+(-1)+backTerm c z i
  have he (i : ℕ) (hi : 0 < c.row z i) : balanceAt c z i * backShift c z i = g i := by
    simpa only [sub_eq_add_neg,g] using back_law hn hz hi
  have hb := bend_minor (k:=c.k) (f:=balanceAt c z) (q:=backShift c z) (g:=g)
    (balance_nonnegative hz hl) (balance_nonnegative hz hr) ht (he _ hl) (he _ hm) (he _ hr)
  obtain ⟨h₀,h₁⟩ := balance_changes c z
  obtain ⟨h₂,h₃⟩ := space_changes c z
  obtain ⟨h₄,h₅⟩ := added_term c.k (spaceAt c z) (backTerm c z) (-1)
  unfold g at hb
  rw [h₄,h₅,h₀,h₁,h₂,h₃] at hb
  unfold backSquare backFactor backSpeed
  linarith only [hb]

end Patterns.Weighted.AxisFlow
