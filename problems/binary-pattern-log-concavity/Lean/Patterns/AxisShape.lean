import Patterns.AxisClosed
import Mathlib.Topology.Order.Monotone

/-!
# When can a third interval occur?

On a closed nonnegative set containing the unit interval there are at most
two intervals exactly when two failures cannot alternate with two later
successes. The right interval may be unbounded or a single point.
For weighted words the two failures have literal finite witnesses.
-/

noncomputable section
namespace Patterns.Weighted.Axis
open Set

/-- A closed interval starting at zero, allowing an infinite right end. -/
def Initial (s : Set ℝ) : Prop :=
  s = Ici 0 ∨ ∃ u : ℝ, 1 ≤ u ∧ s = Icc 0 u

/-- The two shapes from the full-axis theorem, including both degeneracies
of the last interval. -/
def AtMostTwo (s : Set ℝ) : Prop :=
  Initial s ∨ ∃ u v : ℝ, 1 ≤ u ∧ u < v ∧
    (s = Icc 0 u ∪ Ici v ∨ ∃ t, v ≤ t ∧ s = Icc 0 u ∪ Icc v t)

/-- Four points after the guaranteed initial segment. -/
def Alternates (s : Set ℝ) : Prop :=
  ∃ a b c d : ℝ, 0 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧
    a ∉ s ∧ b ∈ s ∧ c ∉ s ∧ d ∈ s

variable {s : Set ℝ}

theorem Initial.down (hs : Initial s) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y)
    (hy : y ∈ s) : x ∈ s := by
  rcases hs with rfl|⟨u,_,rfl⟩
  · exact hx
  · exact ⟨hx,h.trans hy.2⟩

theorem initial_of_down (hc : IsClosed s) (hn : s ⊆ Ici 0) (h1 : 1 ∈ s)
    (hd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → y ∈ s → x ∈ s) : Initial s := by
  by_cases hb : BddAbove s
  · have hm := hc.isGreatest_csSup ⟨1,h1⟩ hb
    exact .inr ⟨_,hm.2 h1,Subset.antisymm (fun _ hx => ⟨hn hx,hm.2 hx⟩)
      fun _ hx => hd hx.1 hx.2 hm.1⟩
  left
  refine Subset.antisymm hn ?_
  intro x hx
  obtain ⟨y,hy,hxy⟩ := not_bddAbove_iff.mp hb x
  exact hd hx hxy.le hy

theorem AtMostTwo.no_alternation (hs : AtMostTwo s) : ¬ Alternates s := by
  rintro ⟨a,b,c,d,ha,hab,hbc,hcd,hfa,hb,hfc,hd⟩
  rcases hs with h|⟨u,v,_,_,h|⟨t,_,h⟩⟩
  · exact hfa (h.down ha hab.le hb)
  · subst s
    rcases hb with hb|hb
    · exact hfa (.inl ⟨ha,hab.le.trans hb.2⟩)
    · exact hfc (.inr ((show v ≤ b from hb).trans hbc.le))
  · subst s
    rcases hb with hb|hb
    · exact hfa (.inl ⟨ha,hab.le.trans hb.2⟩)
    rcases hd with hd|hd
    · exact hfa (.inl ⟨ha,(hab.trans (hbc.trans hcd)).le.trans hd.2⟩)
    · exact hfc (.inr ⟨hb.1.trans hbc.le,hcd.le.trans hd.2⟩)

private theorem split_at_failure (hc : IsClosed s) (hn : s ⊆ Ici 0)
    (h1 : Icc 0 1 ⊆ s) (h : ¬ Alternates s)
    {a b : ℝ} (ha : 0 ≤ a) (hf : a ∉ s) (hab : a < b) (hb : b ∈ s) :
    AtMostTwo s := by
  let l := s ∩ Iic a
  let r := s ∩ Ici a
  have h1a : 1 < a := lt_of_not_ge fun ha' => hf (h1 ⟨ha,ha'⟩)
  have hl : 1 ∈ l := ⟨h1 ⟨zero_le_one,le_rfl⟩,h1a.le⟩
  have hr : b ∈ r := ⟨hb,hab.le⟩
  have lu : IsGreatest l (sSup l) :=
    (hc.inter isClosed_Iic).isGreatest_csSup ⟨_,hl⟩ ⟨a,fun _ hx => hx.2⟩
  have rv : IsLeast r (sInf r) :=
    (hc.inter isClosed_Ici).isLeast_csInf ⟨_,hr⟩ ⟨a,fun _ hx => hx.2⟩
  have hua : sSup l < a :=
    lt_of_le_of_ne lu.1.2 (fun e => hf (e ▸ lu.1.1))
  have hav : a < sInf r :=
    lt_of_le_of_ne rv.1.2 (fun e => hf (e.symm ▸ rv.1.1))
  have eq : l = Icc 0 (sSup l) := by
    refine Subset.antisymm (fun _ hx => ⟨hn hx.1,lu.2 hx⟩) ?_
    rintro x ⟨hx,hxu⟩
    refine ⟨?_,hxu.trans hua.le⟩
    rcases hxu.eq_or_lt with rfl|hxu
    · exact lu.1.1
    exact Classical.byContradiction fun he => h ⟨x,_,a,b,hx,hxu,hua,hab,he,lu.1.1,hf,hb⟩
  have fill : ∀ x y : ℝ, sInf r ≤ x → x ≤ y → y ∈ r → x ∈ r := by
    intro x y hvx hxy hy
    refine ⟨?_,hav.le.trans hvx⟩
    rcases hvx.eq_or_lt with h'|hvx
    · exact h' ▸ rv.1.1
    rcases hxy.eq_or_lt with rfl|hxy
    · exact hy.1
    exact Classical.byContradiction fun he => h ⟨a,_,x,y,ha,hav,hvx,hxy,hf,rv.1.1,he,hy.1⟩
  have cover : s = Icc 0 (sSup l) ∪ r := by
    rw [← eq]
    refine Subset.antisymm ?_ (union_subset (fun _ hx => hx.1) (fun _ hx => hx.1))
    intro x hx
    exact (le_total x a).imp (fun e => ⟨hx,e⟩) (fun e => ⟨hx,e⟩)
  refine .inr ⟨_,_,lu.2 hl,hua.trans hav,?_⟩
  by_cases hbr : BddAbove r
  · have rt : IsGreatest r (sSup r) := (hc.inter isClosed_Ici).isGreatest_csSup ⟨_,hr⟩ hbr
    have er : r = Icc (sInf r) (sSup r) :=
      Subset.antisymm (fun _ hx => ⟨rv.2 hx,rt.2 hx⟩) fun _ hx => fill _ _ hx.1 hx.2 rt.1
    exact .inr ⟨_,rt.2 rv.1,cover.trans (congrArg _ er)⟩
  have er : r = Ici (sInf r) := by
    refine Subset.antisymm (fun _ hx => rv.2 hx) ?_
    intro x hx
    obtain ⟨y,hy,hxy⟩ := not_bddAbove_iff.mp hbr x
    exact fill x y hx hxy.le hy
  exact .inl (cover.trans (congrArg _ er))

theorem shape_iff (hc : IsClosed s) (hn : s ⊆ Ici 0) (h1 : Icc 0 1 ⊆ s) :
    AtMostTwo s ↔ ¬ Alternates s := by
  refine ⟨AtMostTwo.no_alternation,fun h => ?_⟩
  by_cases hf : ∃ a b : ℝ, 0 ≤ a ∧ a ∉ s ∧ a < b ∧ b ∈ s
  · obtain ⟨_,_,ha,hf,hab,hb⟩ := hf
    exact split_at_failure hc hn h1 h ha hf hab hb
  left
  apply initial_of_down hc hn (h1 ⟨zero_le_one,le_rfl⟩)
  intro x y hx hxy hy
  rcases hxy.eq_or_lt with rfl|hlt
  · exact hy
  exact Classical.byContradiction fun he => hf ⟨x,y,hx,he,hlt,hy⟩

variable {P K : ℕ}

/-- A failure of the proposed shape requires two finite witnesses at
different activities, separated and followed by full validity. -/
theorem valid_shape_iff (hp : 1 ≤ P) (hk : 1 ≤ K) :
    AtMostTwo (valid P K) ↔
    ¬ ∃ (a b c d : ℝ) (i j : Center),
      0 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧
      i.fits P K ∧ 0 < i.row a i.k ∧ i.gap a < reference P K a ∧ b ∈ valid P K ∧
      j.fits P K ∧ 0 < j.row c j.k ∧ j.gap c < reference P K c ∧ d ∈ valid P K := by
  rw [shape_iff (valid_closed hp hk) (fun _ hx => hx.1) (unit_valid hp hk)]
  apply not_congr
  constructor
  · rintro ⟨a,b,c,d,ha,hab,hbc,hcd,fa,hb,fc,hd⟩
    obtain ⟨i,hi,ia,gi⟩ := (failure_iff hp hk ha).mp fa
    obtain ⟨j,hj,jc,gj⟩ := (failure_iff hp hk (ha.trans (hab.trans hbc).le)).mp fc
    exact ⟨a,b,c,d,i,j,ha,hab,hbc,hcd,hi,ia,gi,hb,hj,jc,gj,hd⟩
  · rintro ⟨a,b,c,d,i,j,ha,hab,hbc,hcd,hi,ia,gi,hb,hj,jc,gj,hd⟩
    exact ⟨a,b,c,d,ha,hab,hbc,hcd,(failure_iff hp hk ha).mpr ⟨i,hi,ia,gi⟩,hb,
      (failure_iff hp hk (ha.trans (hab.trans hbc).le)).mpr ⟨j,hj,jc,gj⟩,hd⟩

end Patterns.Weighted.Axis
