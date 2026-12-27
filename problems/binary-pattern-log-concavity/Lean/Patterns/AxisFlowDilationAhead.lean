import Patterns.AxisFlowDilationMinor

/-!
# A one-sided bound using the next length

Use the spare room at one further letter as the
nonnegative factor. Interchanging the two reserves
reverses the direction of the slope bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n i k t : ℕ} {c : Center} {z x y : ℝ}

def aheadFactor (c : Center) (z : ℝ) :=
  factorAt c.k (spaceAt c z) (aheadShift c z)

def aheadSpeed (c : Center) (z : ℝ) :=
  ((c.p:ℝ)-2)*aheadShift c z c.k-c.p

def aheadSquare (c : Center) (z : ℝ) :=
  (-((c.p:ℝ)*meanSpan c z)+spanAt c.k (aheadTerm c z))^2 -
    aheadShift c z c.k^2*(4-((c.p:ℝ)-2)*meanSpan c z)^2

theorem ahead_nonneg (hz : 0 < z) (hs : Supported c z) :
    0 ≤ aheadFactor c z := by
  have ht (i : ℕ) : 0 ≤ aheadShift c z i :=
    lengthRatio_nn c (by omega : 1 ≤ c.n+1) i hz.le
  exact factor_nonnegative (f:=spaceAt c z) (q:=aheadShift c z)
    (reserve_mean hz hs.1).2 (reserve_mean hz hs.2.2).2 (ht _) (ht _) (ht _)

theorem ahead_bound {s : LocalAxis.Side} (h : Point P K s z c) (hz : 0 < z) :
    aheadFactor c z * (aheadSpeed c z * bend c z+bendAt c.k (aheadTerm c z)) ≤
      aheadSquare c z := by
  obtain ⟨hl,hm,hr⟩ := h.rows
  have ht : aheadShift c z (c.k-1)*aheadShift c z (c.k+1) ≤ aheadShift c z c.k^2 :=
    ratio_minor h (by omega : c.n ≤ c.n+1+1)
  have hb := bend_minor (k:=c.k) (f:=spaceAt c z) (q:=aheadShift c z)
    (g:=fun i => balanceAt c z i+1+aheadTerm c z i)
    (reserve_mean hz hl).2 (reserve_mean hz hr).2 ht
    (ahead_law hz hl) (ahead_law hz hm) (ahead_law hz hr)
  obtain ⟨h₀,h₁⟩ := balance_changes c z
  obtain ⟨h₂,h₃⟩ := space_changes c z
  obtain ⟨h₄,h₅⟩ := added_term c.k (balanceAt c z) (aheadTerm c z) 1
  rw [h₄,h₅,h₀,h₁,h₂,h₃] at hb
  unfold aheadSquare aheadFactor aheadSpeed
  linarith only [hb]

end Patterns.Weighted.AxisFlow
