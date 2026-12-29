import Patterns.AxisFlowSixSpreadMean

/-!
# All pairs of boundary cuts at width six

The off-diagonal comparison splits according to the larger cross term. The diagonal uses the same weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixSpread

theorem off
    (F : PairFrame 6 c.k (orderAt c) (slotsAt c-e) (slotsAt c-h) i j)
    (he : e ≤ 1) (hh : h ≤ 1) :
    let S := raisedRaw 6 (orderAt c) c.n (slotsAt c-e) i (offset c)
    let T := raisedRaw 6 (orderAt c) c.n (slotsAt c-h) j (offset c)
    Balanced c.k i j (mean c (i+j)) S T := by
  intro S T
  have hs : 0 ≤ S.mid := (F.raised (offset c) c.n).1.center
  rcases hs.eq_or_lt with hm|hm
  · exact zero_left F _ hm.symm
  obtain ⟨hr,hn⟩ := (raised_mid (by decide : 2 ≤ 6)).mp
    (show 0 < (raisedRaw 6 (orderAt c) c.n (slotsAt c-e) i (offset c)).mid from hm)
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le ((F.distance (offset c)).1.le.trans hn)
  have hm' := mean_bound he hh ht hv
  rcases le_or_gt (S.lo*T.hi) (S.mid*T.mid) with h₁|h₁
  · exact turn F hr ht hv hm' (.inl h₁)
  rcases le_total (S.lo*T.hi) (S.hi*T.lo) with h₂|h₂
  · exact turn F hr ht hv hm' (.inr h₂)
  have hx := mean_range he F.lt.le ht
  exact forward F ht hv hm' hx.2 h₁ h₂

theorem cut (hp : c.p=6) (hk : 4 ≤ c.k)
    (hi : j ≤ i) (he : e ≤ boundary c) (hh : h ≤ boundary c) :
    Balanced c.k i j (mean c (i+j)) (raisedCut c e i) (raisedCut c h j) := by
  have hb : boundary c ≤ 1 := by unfold boundary; split <;> omega
  have he' := he.trans hb
  have hh' := hh.trans hb
  change Balanced c.k i j (mean c (i+j)) (raisedRaw c.p (orderAt c) c.n (slotsAt c-e) i (offset c))
    (raisedRaw c.p (orderAt c) c.n (slotsAt c-h) j (offset c))
  rw [hp]
  rcases eq_or_lt_of_le hi with rfl|hj
  · obtain ⟨h₁,h₂,h₃⟩ := slot_range c
    exact equal h₂ (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (fun _ _ => mean_bound he' hh')
  have F := cut_frame (by omega : 4 ≤ c.p) hk hj he hh
  rw [hp] at F
  exact off F he' hh'

end SixSpread

end Patterns.Weighted.AxisFlow
