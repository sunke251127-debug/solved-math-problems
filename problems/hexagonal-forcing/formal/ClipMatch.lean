import ClipBorder
import Band

/-! Truncating all the ends at a region preserves a perfect matching. -/
namespace Hex.Honey
open Finset

theorem pair_line : (fun p => p ∈ ({row 1,row 2} : Finset Pt))=line 2 := by
    ext v
    rw [mem_insert,mem_singleton]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨1,by decide,by decide,rfl⟩
      exact ⟨2,by decide,by decide,rfl⟩
    rintro ⟨i,a,b,rfl⟩
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl <;> simp

theorem pair_map {p q : Pt} (a : Adj p q) :
    ∃ c, ∃ F : Chart c, ({row 1,row 2} : Finset Pt).image F.f={p,q} := by
  obtain ⟨j,rfl⟩ := a
  let F := Chart.base (c:= !tint j) (p-dir j) j (by simp)
  have u : F.f (row 1)=p := by
    change p-dir j+Chart.rot j (row 1)=p
    rw [(show ∀ l, Chart.rot l (row 1)=dir l by decide +kernel) j,sub_add_cancel]
  have w : F.f (row 2)=p+dir j := by
    rw [show row 2=row 1+dir 0 from rfl,← F.move,u]
    change p+dir (j+0)=p+dir j
    rw [(show ∀ i : I, i+0=i by decide +kernel) j]
  exact ⟨_,F,by rw [image_insert,image_singleton,u,w]⟩

theorem domino_match {p q : Pt} (a : Adj p q) : HasPerfect {p,q} := by
  have x : HasPerfect {row 1,row 2} := by
    refine ⟨(band 2).M,?_⟩
    rw [pair_line]
    exact band_pm (by decide)
  obtain ⟨_,F,r⟩ := pair_map a
  rw [← r]
  exact F.perfect x

theorem Pieces.combine {Y : Type} [Fintype Y] (P : Pieces Y) (M : Y → Pt → Pt → Prop)
    (hm : ∀ i, Perfect ⟨(· ∈ P.set i),M i⟩) :
    Perfect ⟨(· ∈ P.all),fun p q => ∃ i, M i p q⟩ := by
  have inside {p q} (i) (r : M i p q) :
      B p ∈ verts (P.set i) ∧ W q ∈ verts (P.set i) :=
    edges_ends ((edge_repr ..).mpr ((hm i).adjacent _ _ r))
  refine ⟨?_,?_,?_,?_⟩
  · rintro p q ⟨i,r⟩
    exact (edge_repr ..).mp (edges_mono (P.suball i) ((edge_repr ..).mpr ((hm i).adjacent _ _ r)))
  · rintro p q ⟨x,m,j,u⟩
    obtain ⟨i,b⟩ := P.at_all.mp m
    obtain ⟨⟨v,y⟩,w,z⟩ := (hm i).cover p q ⟨x,b,j,u⟩
    exact ⟨⟨v,i,y⟩,w,i,z⟩
  · rintro p q r ⟨i,m⟩ ⟨j,u⟩
    obtain rfl := P.unique (inside i m).1 (inside j u).1
    exact (hm i).left _ _ _ m u
  rintro p q r ⟨i,m⟩ ⟨j,u⟩
  obtain rfl := P.unique (inside i m).2 (inside j u).2
  exact (hm i).right _ _ _ m u

theorem Pieces.perfect {Y : Type} [Fintype Y] (P : Pieces Y) (a : ∀ i, HasPerfect (P.set i)) :
    HasPerfect P.all := by
  choose M hm using a
  exact ⟨_,P.combine M hm⟩

theorem Sector.visible_match {Y : Type} [Fintype Y] (Q : Sector Y) (h : Q.Compact) :
    HasPerfect Q.visible := by
  rw [← Q.clipped_all h]
  apply Pieces.perfect
  intro i
  obtain ⟨p,u,v⟩ := Q.chosen i.property
  obtain ⟨j,z,_⟩ := Q.sight_dir h u v
  change HasPerfect (Q.sight i.val)
  rw [z]
  exact domino_match (next_adj p j)

namespace World
open scoped Classical
variable (D : World) {i : D.Area}
theorem clip_join (h : (D.sector i).Compact) {M : Pt → Pt → Prop}
    (l : Perfect ⟨(· ∈ D.eyes i),M⟩) :
    Perfect ⟨(· ∈ D.clip i),fun p q => M p q ∨ D.M p q ∧ B p ∈ D.bulk i⟩ := by
  have u {v} (m : v ∈ verts (D.clip i)) : v ∈ D.bulk i ∨ v ∈ verts (D.eyes i) := by
    rw [clip,verts_union,← sdiff_union_self_eq_union] at m
    exact mem_union.mp m
  have reg {p q} (m : D.M p q) : B p ∈ D.bulk i ↔ W q ∈ D.bulk i := by
    obtain ⟨a,b⟩ := edges_ends (D.edge_sub (e:=(p,q)) m)
    exact (D.bulk_iff a).trans ((congrArg (· ∈ D.middles i) (D.matched (e:=(p,q)) m)).to_iff.trans
      (D.bulk_iff b).symm)
  have out {p q} (m : M p q) : B p ∉ D.bulk i ∧ W q ∉ D.bulk i := by
    obtain ⟨a,b⟩ := edges_ends ((edge_repr (A:=D.eyes i) ..).mpr (l.adjacent _ _ m))
    exact ⟨fun y => (mem_sdiff.mp y).2 a,fun y => (mem_sdiff.mp y).2 b⟩
  have from_pair {p q} (m : D.M p q) (a : B p ∈ D.bulk i) : Edge (· ∈ D.clip i) p q := by
    have v := (mem_sdiff.mp a).1
    have y := (D.atMiddle.mp ((D.bulk_iff (D.site_sub i v)).mp a)).2
    have e := D.site_edge (D.edge_sub (e:=(p,q)) m) (Or.inl rfl) y v
    exact (edge_repr ..).mp (edges_mono subset_union_left e)
  refine ⟨?_,?_,?_,?_⟩
  · rintro p q (r|⟨m,a⟩)
    · exact (edge_repr ..).mp (edges_mono subset_union_right
        ((edge_repr (A:=D.eyes i) ..).mpr (l.adjacent _ _ r)))
    exact from_pair m a
  · intro p q e
    obtain ⟨a,b⟩ := edges_ends ((edge_repr (A:=D.clip i) ..).mpr e)
    obtain ⟨⟨x,m⟩,y,t⟩ := D.pm.cover p q ((edge_repr ..).mp
      (edges_mono (D.clip_card h).1 ((edge_repr ..).mpr e)))
    constructor
    · rcases u a with g|g
      · exact ⟨x,.inr ⟨m,g⟩⟩
      obtain ⟨p',q',k,w⟩ := (live_repr ..).mp g
      rcases w with w|w
      · have r : p=p' := congrArg Prod.snd w
        subst p'
        obtain ⟨j,f⟩ := (l.cover _ _ k).1
        exact ⟨_,.inl f⟩
      exact Bool.noConfusion (congrArg Prod.fst w)
    rcases u b with g|g
    · exact ⟨y,.inr ⟨t,(reg t).mpr g⟩⟩
    obtain ⟨p',q',k,w⟩ := (live_repr ..).mp g
    rcases w with w|w
    · exact Bool.noConfusion (congrArg Prod.fst w)
    have r : q=q' := congrArg Prod.snd w
    subst q'
    obtain ⟨j,f⟩ := (l.cover _ _ k).2
    exact ⟨_,.inl f⟩
  · rintro p q r (m|⟨m,a⟩) (t|⟨t,b⟩)
    · exact l.left _ _ _ m t
    · exact ((out m).1 b).elim
    · exact ((out t).1 a).elim
    exact D.pm.left _ _ _ m t
  rintro p q r (m|⟨m,a⟩) (t|⟨t,b⟩)
  · exact l.right _ _ _ m t
  · exact ((out m).2 ((reg t).mp b)).elim
  · exact ((out t).2 ((reg m).mp a)).elim
  exact D.pm.right _ _ _ m t

theorem clip_perfect (h : (D.sector i).Compact) : HasPerfect (D.clip i) := by
  obtain ⟨_,l⟩ : HasPerfect (D.eyes i) := (D.sector i).visible_match h
  exact ⟨_,D.clip_join h l⟩
end World
end Hex.Honey
