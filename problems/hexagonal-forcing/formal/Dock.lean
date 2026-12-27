import CutFace

namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {t : D.Gate} {k : ℕ}

structure Trim (t : D.Gate) : Prop where
  small : ∀ i, (D.sector i).Compact
  slim : Narrow (D.room t.val) D.rest (D.hue t.val)
  size : (D.room t.val).card=2*D.numRegion t

theorem compact_area (hk : 2 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (i) : (D.sector i).Compact := by
  have a := D.outer_region hk l z i
  have r := a.2.1
  unfold Region.listed at r
  exact ⟨a.2.2,show 2 ≤ (D.figures i).q by omega⟩

theorem trimmed (hk : 2 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (t : D.Gate) (n : D.innerEnd t=0) :
    D.Trim t := by
  have h := D.compact_area hk l z
  have e := D.outer_end hk l z t
  have d : Disjoint (D.room t.val) D.rest := D.room_sep.symm.mono_left (D.terminals.suball t)
  have m : EndEquality (D.room t.val) D.rest (D.hue t.val) :=
    ⟨D.end_flat (D.gate t),D.end_balanced (D.gate t),D.guarded (D.gate t) D.rest_sub d,d,
      (D.uses t).trans (by omega)⟩
  refine ⟨h,⟨m,?_,?_⟩,by omega⟩
  · intro p a
    obtain ⟨r,v⟩ := mem_filter.mp a
    obtain ⟨u,w⟩ := zone_here r
    exact (D.sector u).sides_exact (h u).small (h u).two w
      (((D.sector u).tag (i:=t)).mpr v)
  · intro p a q b g
    obtain ⟨u,w⟩ := zone_here (mem_filter.mp a).1
    obtain ⟨v,r⟩ := zone_here (mem_filter.mp b).1
    have e' := (regions D.rest).unique_adj w r g
    subst v
    exact g.ne ((D.sector u).unique_touch (h u)
      (i:=t) (mem_filter.mpr ⟨w,(mem_filter.mp a).2⟩) (mem_filter.mpr ⟨r,(mem_filter.mp b).2⟩))

structure Dock (i : D.Area) (t : D.Gate) (F : Chart (D.hue t.val)) : Prop where
  pos : F.f (0,0) ∈ i.val
  left : F.f (1,0) ∈ D.room t.val
  right : F.f (0,1) ∈ D.room t.val

theorem dock_exists (h : (D.sector i).Compact) (g : t ∈ D.split.neighbors i) :
    ∃ F, D.Dock i t F := by
  obtain ⟨p,m,v⟩ := (D.sector i).chosen (i:=t) g
  obtain ⟨j,a,s⟩ := (D.sector i).sight_dir h m v
  have u : p+dir j ∈ (D.sector i).sight t := by rw [a];exact mem_insert_self ..
  have w : p+dir (j+1) ∈ (D.sector i).sight t := by rw [a];simp
  let F := Chart.base (c:=D.hue t.val) p j s
  have k : F.f (0,0)=p := by
    change p+Chart.rot j (0,0)=p
    rw [(show ∀ i, Chart.rot i (0,0)=0 by decide +kernel),add_zero]
  have q : F.f (1,0)=p+dir j := by
    have e := F.move (0,0) 0
    rw [k] at e
    exact e.symm.trans (by change p+dir (j+0)=_;rw [(show ∀ i : I, i+0=i by decide +kernel)])
  have r : F.f (0,1)=p+dir (j+1) := by
    have e := F.move (0,0) 1
    rw [k] at e
    exact e.symm
  exact ⟨F,by constructor;rw [k];exact m;rw [q];exact (mem_filter.mp u).1;rw [r];exact (mem_filter.mp w).1⟩

namespace Dock
variable {D} {F : Chart (D.hue t.val)} (A : D.Dock i t F)
include A

theorem pair : EndPair (D.room t.val) D.rest F :=
  ⟨zone_sub i A.pos,A.left,A.right⟩
theorem swap : D.Dock i t F.swap := ⟨A.pos,A.right,A.left⟩
theorem tag : t ∈ (D.sector i).tags (F.f (0,0)) :=
  (D.sector i).tag.mpr (mem_filter.mp A.pair.touch).2
theorem link : t ∈ D.split.neighbors i := (D.sector i).incident A.pos A.tag

theorem window (h : D.Trim t) (d : (D.figures i).D=0) :
    Window (D.bare i) (D.eyes i) F := by
  let Q := D.sector i
  have a : Q.Compact := h.small i
  have w := Q.saturated a d
  have l := Q.visible_far a
  have c : F.f (0,0) ∉ Q.core := fun n => Q.core_far a n (i:=t) A.left (F.adj (by decide +kernel))
  have p : F.f (0,0) ∈ halo Q.core := (mem_union.mp
    (Q.over_core (Q.neutral a d).2.1 A.pos)).resolve_left c
  have b := (Q.visible_pair a A.pos A.tag A.left).mpr (F.adj (by decide +kernel))
  have g := (Q.visible_pair a A.pos A.tag A.right).mpr (F.adj (by decide +kernel))
  refine ⟨w.ring,w.whole,l,w.bright,p,?_,b,?_⟩
  · obtain ⟨⟨q,m,y⟩,_⟩ := in_halo.mp p
    obtain ⟨j,rfl⟩ := F.back y.symm
    have lx : F.f (1,0) ∉ Q.core := fun u => disjoint_left.mp l (mem_union_left _ u) b
    have rx : F.f (0,1) ∉ Q.core := fun u => disjoint_left.mp l (mem_union_left _ u) g
    have u : F.f (1,-1) ∉ Q.core := fun v => Q.core_far a v (i:=t) A.left (F.adj (by decide +kernel))
    have v : F.f (-1,1) ∉ Q.core := fun u => Q.core_far a u (i:=t) A.right (F.adj (by decide +kernel))
    rcases (show ∀ j : I, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 by decide +kernel) j with
      rfl|rfl|rfl|rfl|rfl|rfl
    · exact (lx m).elim
    · exact (rx m).elim
    · exact (v m).elim
    · exact .inl m
    · exact .inr m
    · exact (u m).elim
  · intro r k n m
    rcases mem_union.mp m with e|e
    · exact Q.core_far a e (i:=t) A.left (F.adj k)
    obtain ⟨u,_,z⟩ := Q.in_visible.mp e
    have y : u=t := D.terminals.unique_adj (mem_filter.mp z).1 A.left (F.adj k)
    subst u
    have m' : F.f r ∈ D.room t.val := (mem_filter.mp z).1
    have f := (Q.visible_pair a A.pos A.tag m').mp e
    have j : F.f r ∈ nbr (F.f (0,0)) ∩ D.room t.val := mem_inter.mpr ⟨mem_nbr.mpr f,m'⟩
    rw [A.pair.two h.slim,mem_insert,mem_singleton] at j
    exact j.elim (F.ne k.ne) (F.ne n)
end Dock
end Hex.Honey.World
