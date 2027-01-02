import Patterns.AxisFlowPivotMeanPosition

/-!
# Combining all comparisons at one pair of hit indices

The scalar input is used only for a strictly larger forward product
and a positive central entry. The reverse, diagonal and vanishing
cases are independent of it.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem FiveForward.off (H : FiveForward)
    (F : PairFrame 5 c.k (orderAt c) (slotsAt c-e) (slotsAt c-h) i j)
    (he : e ≤ 1) (hh : h ≤ 1) :
    let S := raisedRaw 5 (orderAt c) c.n (slotsAt c-e) i (offset c)
    let T := raisedRaw 5 (orderAt c) c.n (slotsAt c-h) j (offset c)
    S.Balanced c.k i j (fiveMean c (i+j)) T := by
  intro S T
  have hs : 0 ≤ S.mid := (F.raised (offset c) c.n).1.center
  rcases hs.eq_or_lt with hm|hm
  · exact F.five_zero _ hm.symm
  obtain ⟨hr,hn⟩ := (raised_mid (by decide : 2 ≤ 5)).mp
    (show 0 < (raisedRaw 5 (orderAt c) c.n (slotsAt c-e) i (offset c)).mid from hm)
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le ((F.distance (offset c)).1.le.trans hn)
  have hm' := five_mean_bound he hh ht hv
  rcases le_or_gt (S.lo*T.hi) (S.mid*T.mid) with h₁|h₁
  · exact F.five_pay_turn hr ht hv hm' (.inl h₁)
  rcases le_total (S.lo*T.hi) (S.hi*T.lo) with h₂|h₂
  · exact F.five_pay_turn hr ht hv hm' (.inr h₂)
  have hx := five_mean_range he F.lt.le ht
  exact F.five_pay_forward H ht hv hm' hx.1 hx.2 h₁ h₂

theorem FiveForward.cut (H : FiveForward) (hp : c.p=5) (hk : 4 ≤ c.k)
    (hi : j ≤ i) (he : e ≤ boundary c) (hh : h ≤ boundary c) :
    (raisedCut c e i).Balanced c.k i j (fiveMean c (i+j)) (raisedCut c h j) := by
  have hb : boundary c ≤ 1 := by unfold boundary; split <;> omega
  have he' := he.trans hb
  have hh' := hh.trans hb
  change (raisedRaw c.p (orderAt c) c.n (slotsAt c-e) i (offset c)).Balanced _ _ _ _
    (raisedRaw c.p (orderAt c) c.n (slotsAt c-h) j (offset c))
  rw [hp]
  rcases eq_or_lt_of_le hi with rfl|hj
  · obtain ⟨h₁,h₂,h₃⟩ := slot_range c
    exact five_same_pay h₂ (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (fun _ _ => five_mean_bound he' hh')
  have F := cut_frame (by omega : 4 ≤ c.p) hk hj he hh
  rw [hp] at F
  exact H.off F he' hh'

end Patterns.Weighted.AxisFlow
