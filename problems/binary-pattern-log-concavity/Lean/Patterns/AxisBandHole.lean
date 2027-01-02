import Patterns.AxisBandResize
import Patterns.AxisBandTriple

/-!
# Two disjoint intervals of failure with one column per interval

Each interval now keeps the same orientation, split and score
all the way from departure to recovery. Only the word length
may change. There is a genuine unrestricted success between
the two intervals and another after them.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Joint LocalAxis Filter Set Topology

variable {P K J N : ℕ} {s : Side} {a b t z : ℝ} {c : Center}

def Hole (P K : ℕ) (v w : ℝ) (c : Center) : Prop :=
  v < w ∧ Point P K .left w c ∧
    (∀ z ∈ Ioo v w, ¬ColumnPass P K c z) ∧
    ∃ n, ∃ hn : 1 ≤ n, Point P K .right v (resize c n hn)

def Pair (P K J : ℕ) (b d : ℝ) : Prop :=
  ∃ (a u v w : ℝ) (i l : Center),
    u ≤ b ∧ b ≤ v ∧ w ≤ d ∧
    Edge P K J .left u i ∧ Edge P K J .left w l ∧
    Hole P K a u i ∧ Hole P K v w l

variable {u v w d : ℝ}

theorem Hole.start (h : Hole P K v w c) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    1 < v ∧ IsAlgebraic ℚ v ∧ ColumnPass P K c v := by
  obtain ⟨n,hn,hh⟩ := h.2.2.2
  have he := hh.arithmetic hp hk
  exact ⟨he.2,he.1,hh.2.1⟩

theorem Hole.fails (h : Hole P K v w c) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hz : z ∈ Ioo v w) : z ∉ valid P K :=
  fun hv => h.2.2.1 z hz (column_pass hp hk hv h.2.1.2.2.1.1)

theorem Point.after_pass (h : Point P K .left w c) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hb : b ∈ valid P K) (hb' : 0 < b) (hbw : b < w) :
    ∃ v, b ≤ v ∧ Hole P K v w c := by
  obtain ⟨v,⟨hl,hu⟩,hf,he⟩ := column_exit hp hk hb'
    (column_pass hp hk hb h.2.2.1.1) hbw h
  exact ⟨v,hl,hu,h,hf,he⟩

theorem Triple.pair (h : Triple P K J b d) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hj : firstOddAtLeast K ≤ J) (hb : b ∈ valid P K) : Pair P K J b d := by
  obtain ⟨u,y,w,i,m,l,hu,hy,hyw,hw,hi,_,hl⟩ := h
  have ht := (hi.arithmetic hp hk).2
  obtain ⟨a,_,ha⟩ := (hi.point hp hk hj).after_pass hp hk
    (unit_valid hp hk ⟨zero_le_one,le_rfl⟩) one_pos ht
  obtain ⟨v,hv,hv'⟩ := (hl.point hp hk hj).after_pass hp hk hb
    (zero_lt_one.trans (ht.trans_le hu)) (hy.trans_lt hyw)
  exact ⟨a,u,v,w,i,l,hu,hv,hw,hi,hl,ha,hv'⟩

theorem Pair.obstruction (h : Pair P K J b d) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hb : b ∈ valid P K) (hd : d ∈ valid P K) : ¬AtMostTwo (valid P K) := by
  obtain ⟨a,u,v,w,i,l,hu,hv,hw,_,_,ha,hl⟩ := h
  obtain ⟨x,hax,hxu⟩ := exists_between ha.1
  obtain ⟨y,hvy,hyw⟩ := exists_between hl.1
  exact fun hs => hs.no_alternation
    ⟨x,b,y,d,(zero_lt_one.trans ((ha.start hp hk).1.trans hax)).le,
      hxu.trans_le hu,hv.trans_lt hvy,hyw.trans_le hw,
      ha.fails hp hk ⟨hax,hxu⟩,hb,hl.fails hp hk ⟨hvy,hyw⟩,hd⟩

theorem pairs (hp : 1 ≤ P) (hk : 1 ≤ K) :
    ¬AtMostTwo (valid P K) ↔
      ∃ b ∈ valid P K, ∃ d ∈ valid P K, ∀ᶠ J in atTop, Pair P K J b d := by
  constructor
  · intro hn
    obtain ⟨b,hb,d,hd,h⟩ := persist hp hk hn
    refine ⟨b,hb,d,hd,?_⟩
    filter_upwards [h,eventually_ge_atTop (firstOddAtLeast K)] with J he hj
    exact he.pair hp hk hj hb
  rintro ⟨b,hb,d,hd,h⟩
  obtain ⟨J,hj⟩ := h.exists
  exact hj.obstruction hp hk hb hd

end Patterns.Weighted.AxisBand
