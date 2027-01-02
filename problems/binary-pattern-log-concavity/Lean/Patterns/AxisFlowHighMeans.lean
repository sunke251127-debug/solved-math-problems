import Patterns.AxisFlowHighAdvance

/-!
# Restoring the preceding order

At the same order the two-step estimate spends
at most a fiftieth of p times the load. Restoring
order s−1 keeps the cost below a twentieth.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRow.left_gap (H : HighRow m p n r s) :
    highBase m r-1/20*(p:ℝ)*loadFactor p n s ≤
      freeMean (tier m p n (r-1) 0) (s-1)-freeMean (tier m p n (r+1) 0) s := by
  have hr := H.r_pos
  have hs := H.s_pos
  obtain ⟨i,rfl⟩ : ∃ i, r=i+1 := ⟨r-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, s=j+1 := ⟨s-1,by omega⟩
  have ha := H.advance
  have hb := H.charge (Nat.le_succ i)
  simp only [highBase,Nat.add_sub_cancel]
  linarith only [ha,hb,mul_nonneg (Nat.cast_nonneg p) H.load.1.le]

theorem HighRow.estimate (H : HighRow m p n r s) : highMean m p n r s :=
  ⟨H.right_mean,H.left_gap⟩

end Patterns.Weighted.AxisFlow
