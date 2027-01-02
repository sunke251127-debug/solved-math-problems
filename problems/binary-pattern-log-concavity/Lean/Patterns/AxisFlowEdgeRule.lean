import Patterns.AxisFlowEdgeCharge

/-!
# A criterion for excluding every length below a given offset

The inequality involves only the score, the activity
and an auxiliary width exponent. It proves a strict
gap larger than one for all four orientations.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {P K p n k j d i a l : ℕ} {c : Center} {x y z w u v b e t : ℝ}

theorem edge_rule (hp : 4 ≤ c.p) (hd : 3 ≤ d) (hz : 0 ≤ z)
    (hw : (d:ℝ)+2 ≤ 2*w) (hu : 2*w ≤ c.k) (hi : j+1 ≤ c.p-2)
    (ha : 32*((d:ℝ)+2)*(1+z)*w^(j+1) ≤ (c.k:ℝ)^j)
    (hn : c.n ≤ 2*c.k+d) : 1 < c.gap z := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hw' : 0 ≤ w := by linarith only [hd',hw]
  have hk : d ≤ c.k := by
    exact_mod_cast (show (d:ℝ) ≤ c.k by linarith only [hw,hu])
  have hy : (2:ℝ) ≤ c.k := by exact_mod_cast (show 2 ≤ c.k by omega)
  obtain ⟨hx,hx',hh⟩ := edge_offset hd hw hu hn
  apply edge_gap hp hd hk hn hz hx hx' hh
  rw [rowError,allowanceAt,discount,show Nat.choose 2 2=1 by decide,Nat.cast_one,div_one,
    sub_sub_cancel,Nat.cast_add,Nat.cast_ofNat]
  exact edge_charge hy hz hw' (by linarith only [hu,hw']) hi ha

theorem edge_four (hp : 4 ≤ c.p) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z ≤ 1187800) (hn : c.n ≤ 2*c.k+4000) :
    1 < c.gap z := by
  have hh : (1000000000000000000:ℝ) ≤ c.k := by exact_mod_cast hk
  apply edge_rule hp (by decide : 3 ≤ 4000) hz (w:=2100) (j:=1)
    (by norm_num) (by linarith only [hh]) (by omega) _ hn
  norm_num
  linarith only [ht,hh]

theorem edge_five (hp : 5 ≤ c.p) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z ≤ 1187800) (hn : c.n ≤ 2*c.k+10000000) :
    1 < c.gap z := by
  have hh : (1000000000000000000:ℝ) ≤ c.k := by exact_mod_cast hk
  apply edge_rule (by omega : 4 ≤ c.p) (by decide : 3 ≤ 10000000) hz (w:=6000000) (j:=2)
    (by norm_num) (by linarith only [hh]) (by omega) _ hn
  have hs := pow_le_pow_left₀ (by norm_num) hh 2
  norm_num at hs ⊢
  linarith only [ht,hs]

end Patterns.Weighted.AxisFlow
