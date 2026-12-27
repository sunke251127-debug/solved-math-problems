import Patterns.AxisBandBoundary

/-!
# Three boundary centers for every sufficiently large score ceiling

A four-point failure of the unrestricted shape gives two returns
and an intervening departure. Both successful weights are fixed
independently of J. The first two edges may coincide.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Joint LocalAxis LongPattern LastShift CriticalOrder Filter Set Topology

variable {P K J N : ℕ} {s : Side} {a b t z : ℝ} {c : Center}

def Triple (P K J : ℕ) (b d : ℝ) : Prop :=
  ∃ (u v w : ℝ) (i m l : Center),
    u ≤ b ∧ b ≤ v ∧ v < w ∧ w ≤ d ∧
    Edge P K J .left u i ∧ Edge P K J .right v m ∧ Edge P K J .left w l

variable {x d : ℝ}

theorem triple (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ha : 0 ≤ a) (hab : a < b) (hbx : b < x) (hxd : x < d)
    (hfa : a ∉ LongPattern.window P K J) (hb : b ∈ LongPattern.window P K J)
    (hfx : x ∉ LongPattern.window P K J) (hd : d ∈ LongPattern.window P K J) :
    Triple P K J b d := by
  have hb' := ha.trans_lt hab
  have hx := hb'.trans hbx
  have hcap := window_cap hp hk hj hd
  have hx' : x ∈ cap P K :=
    ⟨hx.le,hcap.2.trans (((coeff_strict hp (firstOddAtLeast_pos K hk)) hx.le hd.1 hxd).le)⟩
  obtain ⟨u,i,_,hu,hi⟩ := enter hp hk hj ha hfa hab hb
  obtain ⟨v,m,hv,hvx,hm,_⟩ := leave hp hk hj hb' hb hbx hfx hx'
  obtain ⟨w,l,hxw,hw,hl⟩ := enter hp hk hj hx.le hfx hxd hd
  exact ⟨u,v,w,i,m,l,hu,hv,hvx.trans hxw,hw,hi,hm,hl⟩

theorem outside (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : z ∉ valid P K) :
    ∀ᶠ J in atTop, z ∉ LongPattern.window P K J := by
  rw [valid_iff_windows hp hk] at hz
  push Not at hz
  obtain ⟨M,hm,h⟩ := hz
  filter_upwards [eventually_ge_atTop M] with J hj
  exact fun hv => h (window_anti hp hk hm hj hv)

theorem persist (hp : 1 ≤ P) (hk : 1 ≤ K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ b ∈ valid P K, ∃ d ∈ valid P K, ∀ᶠ J in atTop, Triple P K J b d := by
  have ha : Alternates (valid P K) :=
    Classical.byContradiction fun h =>
      hn ((shape_iff (valid_closed hp hk) (fun _ hv => hv.1) (unit_valid hp hk)).mpr h)
  obtain ⟨a,b,x,d,ha,hab,hbx,hxd,hfa,hb,hfx,hd⟩ := ha
  refine ⟨b,hb,d,hd,?_⟩
  filter_upwards [eventually_ge_atTop (firstOddAtLeast K),outside hp hk hfa,
    outside hp hk hfx] with J hj hfa' hfx'
  exact triple hp hk hj ha hab hbx hxd hfa' (valid_subset hp hk hj hb)
    hfx' (valid_subset hp hk hj hd)

theorem Triple.obstruction (h : Triple P K J b d) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hb : b ∈ valid P K) (hd : d ∈ valid P K) : ¬AtMostTwo (valid P K) := by
  obtain ⟨u,v,w,i,m,l,hu,hv,hvw,hw,hi,hm,_⟩ := h
  obtain ⟨a,ha,hau,hfa⟩ := hi.left_failure hp hk
  obtain ⟨x,hvx,hxd,hfx⟩ := hm.right_failure hp hk (hvw.trans_le hw)
  exact fun hs => hs.no_alternation ⟨a,b,x,d,ha,hau.trans_le hu,hv.trans_lt hvx,hxd,
    hfa,hb,hfx,hd⟩

theorem shape (hp : 1 ≤ P) (hk : 1 ≤ K) :
    AtMostTwo (valid P K) ↔ ∀ b ∈ valid P K, ∀ d ∈ valid P K,
      ∃ᶠ J in atTop, ¬Triple P K J b d := by
  constructor
  · intro hs b hb d hd
    exact (Eventually.of_forall fun J (h : Triple P K J b d) =>
      h.obstruction hp hk hb hd hs).frequently
  intro h
  by_contra hn
  obtain ⟨b,hb,d,hd,he⟩ := persist hp hk hn
  obtain ⟨_,hx,hy⟩ := ((h b hb d hd).and_eventually he).exists
  exact hx hy

end Patterns.Weighted.AxisBand
