import FullHull
import WheelBase

/-! Replace a terminal, for purposes of one sector, by its two visible
cells. This is an operation on the actual coordinates of the sector. -/
namespace Hex.Honey
open Finset

theorem flat_pair {p q : Pt} (a : Adj p q) : Flat {p,q} := by
  have n := a.ne
  have g := (flat_one q).linked.add (mem_singleton_self _) a.symm
  have d := disjoint_singleton_left.mpr (show p ∉ ({q} : Finset Pt) by simp [n])
  have j := join_chi d
  have e := join_sum d
  have f := tips_formula d
  have o : segs {p} {q}=1 := by
    rw [segs_one (by simp [n]),degree_nbr,inter_eq_right.mpr
      (singleton_subset_iff.mpr (mem_nbr.mpr a)),card_singleton]
  rw [o,twice_one_right,twice_one_right] at e
  rw [o] at f
  rw [singleton_union,chi_one,chi_one] at j
  exact (flat_iff (insert_nonempty ..) g).mpr (by omega)

namespace Sector
variable {Y : Type} [Fintype Y] (Q : Sector Y) {p : Pt} {i : Y}
structure Compact : Prop where
  small : Q.qnum + 4*Q.data.D ≤ 12
  two : 2 ≤ Q.qnum

abbrev sight (i : Y) := contact (Q.T.set i) Q.A
theorem unique_touch (h : Q.Compact) {x y}
    (a : x ∈ contact Q.A (Q.T.set i)) (b : y ∈ contact Q.A (Q.T.set i)) : x=y :=
  card_le_one.mp (Q.all_short h.small i) _ a _ b

theorem sight_nbr (h : Q.Compact) (u : p ∈ Q.A) (v : i ∈ Q.tags p) :
    Q.sight i=nbr p ∩ Q.T.set i := by
  ext r
  rw [sight,in_contact,mem_inter,mem_nbr]
  refine ⟨fun ⟨a,y,b,t⟩ => ⟨?_,a⟩,fun ⟨a,b⟩ => ⟨b,_,u,a.symm⟩⟩
  have z := Q.unique_touch h (Q.tag_eq.mpr ⟨u,v⟩) (in_contact.mpr ⟨b,r,a,t.symm⟩)
  exact z.symm ▸ t.symm

set_option maxHeartbeats 7000000 in
theorem run_tint (m : Mask) (c : Bool) (a : runs m c) (n : six m=2) (j : I)
    (t : turn m j=true) : tint j= !c := by
  revert c n t
  refine cases6 (P:=fun m => ∀ c, runs m c → six m=2 →
      turn m j=true → tint j= !c) ?_ m
  revert j
  decide +kernel

theorem sight_dir (h : Q.Compact) (u : p ∈ Q.A) (v : i ∈ Q.tags p) :
    ∃ j, Q.sight i={p+dir j,p+dir (j+1)} ∧ tint j= !Q.hue i := by
  obtain ⟨j,a⟩ := ((Q.regular i).run u (Q.tag.mp v)).2.2
  have s := Q.sides_exact h.small h.two u v
  have g : tint j= !Q.hue i := by
    rw [degree_six] at s
    have r := (Q.regular i).pattern _ u
    exact run_tint _ _ r s j a
  simp only [turn,Bool.and_eq_true,true_bits] at a
  rw [degree_nbr] at s
  refine ⟨j,?_,g⟩
  rw [Q.sight_nbr h u v]
  have y := (next_adj p j).ne
  exact (eq_of_subset_of_card_le
    (insert_subset (mem_inter.mpr ⟨mem_nbr.mpr ⟨_,rfl⟩,a.1⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_nbr.mpr ⟨_,rfl⟩,a.2⟩)))
    (by rw [s];simp [y])).symm

theorem sight_pair (h : Q.Compact) (a : i ∈ Q.near) :
    Flat (Q.sight i) ∧ (Q.sight i).card=2 := by
  obtain ⟨p,u,v⟩ := Q.chosen a
  obtain ⟨j,b,_⟩ := Q.sight_dir h u v
  have t := next_adj p j
  rw [b]
  exact ⟨flat_pair t,by simp [t.ne]⟩

def visible := Q.near.biUnion Q.sight
theorem in_visible : p ∈ Q.visible ↔ ∃ i ∈ Q.near, p ∈ Q.sight i := mem_biUnion
theorem visible_pair (h : Q.Compact) (m : p ∈ Q.A) (v : i ∈ Q.tags p)
    {x} (g : x ∈ Q.T.set i) : x ∈ Q.visible ↔ Adj p x := by
  constructor
  · intro b
    obtain ⟨j,_,m'⟩ := Q.in_visible.mp b
    have e : i=j := Q.T.unique_cell g (mem_filter.mp m').1
    subst j
    rw [Q.sight_nbr h m v] at m'
    exact mem_nbr.mp (mem_inter.mp m').1
  · exact fun b => Q.in_visible.mpr ⟨i,Q.incident m v,in_contact.mpr ⟨g,p,m,b.symm⟩⟩

def clipped (h : Q.Compact) : Pieces Q.near where
  set i := Q.sight i.val
  non i := (Q.sight_pair h i.property).1.non
  link i := (Q.sight_pair h i.property).1.linked
  sep := by
    intro x y n
    exact (Q.T.sep (show x.val ≠ y.val from fun z => n (Subtype.ext z))).mono
      (verts_mono (filter_subset ..)) (verts_mono (filter_subset ..))

theorem clipped_all (h : Q.Compact) : (Q.clipped h).all=Q.visible := by
  ext p
  rw [Pieces.at_all,Q.in_visible]
  exact ⟨fun ⟨i,m⟩ => ⟨_,i.property,m⟩,fun ⟨i,n,m⟩ => ⟨⟨i,n⟩,m⟩⟩

theorem visible_count (h : Q.Compact) : Q.visible.card=2*Q.qnum ∧ chi Q.visible=Q.qnum := by
  rw [← Q.clipped_all h,Pieces.card,Pieces.euler]
  have u (i : Q.near) : Flat ((Q.clipped h).set i) ∧ ((Q.clipped h).set i).card=2 :=
    Q.sight_pair h i.property
  rw [sum_congr (s₁:=univ) rfl (g:=fun _ => 2) (fun i _ => (u i).2),
      sum_congr (s₁:=univ) rfl (g:=fun _ => (1:ℤ)) (fun i _ => (u i).1.chi_eq)]
  simp [qnum,mul_comm]

theorem visible_sub : Q.visible ⊆ Q.band := by
  intro x m
  obtain ⟨i,a,t⟩ := Q.in_visible.mp m
  exact Q.T.subset a (mem_filter.mp t).1
end Sector
end Hex.Honey
