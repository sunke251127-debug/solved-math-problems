import Patterns.AxisBandTriple
import Patterns.AxisBandColumn

/-!
# A right contact arbitrarily close to a true success

Fix the last unrestricted success before the second
failure. Every interval immediately to its right contains a
departure for each sufficiently high finite score ceiling.
There is a later unrestricted success beyond this contact.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand LocalAxis Joint LongPattern LastShift CriticalOrder Filter Set

variable {P K J : ℕ} {c : Center} {a b d z : ℝ}

def NearExit (P K J : ℕ) (b d t : ℝ) : Prop :=
  ∃ (u v : ℝ) (i l : Center), u ≤ b ∧ b ≤ v ∧ v < t ∧ v < d ∧
    Edge P K J .left u i ∧ Edge P K J .right v l

theorem near_exit (hp : 1 ≤ P) (hk : 1 ≤ K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ b ∈ valid P K, 0 < b ∧ ∃ d ∈ valid P K, ∀ t > b,
      ∀ᶠ J in atTop, NearExit P K J b d t := by
  have ha : Alternates (valid P K) :=
    Classical.byContradiction fun h =>
      hn ((shape_iff (valid_closed hp hk) (fun _ hv => hv.1) (unit_valid hp hk)).mpr h)
  obtain ⟨a,b,x,d,ha,hab,hbx,hxd,hfa,hb,hfx,hd⟩ := ha
  obtain ⟨w,hw,hbw,hwx,hg⟩ := last_pass (valid_closed hp hk) hb hbx hfx
  have hw' := (ha.trans_lt hab).trans_le hbw
  refine ⟨w,hw,hw',d,hd,?_⟩
  intro t ht
  obtain ⟨y,hwy,hy⟩ := exists_between (lt_min hwx ht)
  have hy' := hw'.trans hwy
  have hyd := (lt_min_iff.mp hy).1.trans hxd
  have hfy : y ∉ valid P K := hg ⟨hwy,(lt_min_iff.mp hy).1⟩
  filter_upwards [eventually_ge_atTop (firstOddAtLeast K),outside hp hk hfa,
    outside hp hk hfy] with J hj hfa' hfy'
  have he := valid_subset hp hk hj hw
  have hc := window_cap hp hk hj (valid_subset hp hk hj hd)
  have hyc : y ∈ cap P K :=
    ⟨hy'.le,hc.2.trans ((coeff_strict hp (firstOddAtLeast_pos K hk)) hy'.le hc.1 hyd).le⟩
  obtain ⟨u,i,_,hu,hi⟩ := enter hp hk hj ha hfa' (hab.trans_le hbw) he
  obtain ⟨v,l,hv,hvy,hl,_⟩ := leave hp hk hj hw' he hwy hfy' hyc
  exact ⟨u,v,i,l,hu,hv,hvy.trans (lt_min_iff.mp hy).2,hvy.trans hyd,hi,hl⟩

end Patterns.Weighted.AxisFlow
