import EstuaryRanks

/-! The labelled simple graph on the areas. Two distinct areas are adjacent if they meet one common terminal. A triangle in this graph always comes from one terminal. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Skeleton
open Sections Estuary
variable {n m : ℕ} {u : E.Gate} {w : List ℕ}


def near (D : World) (i j : D.Area) : Prop :=
  i≠j ∧ ∃ t, i ∈ D.adjacentAreas t ∧ j ∈ D.adjacentAreas t

structure Iso (D E : World) where
  f : D.Area ≃ E.Area
  cells : ∀ i, i.val.card=(f i).val.card
  edges : ∀ i j, near D i j ↔ near E (f i) (f j)

theorem triangle (x : i ∈ D.adjacentAreas t) (y : j ∈ D.adjacentAreas t)
    {z : D.Area} (b : i≠j) (p : near D i z) (q : near D j z) :
    z ∈ D.adjacentAreas t := by
  obtain ⟨d,u,e,h⟩ := p
  obtain ⟨_,v,f,g⟩ := q
  obtain ⟨U,V,c,r,w⟩ := D.tree_cut x
  have l := ((w j t (D.at_area.mp y)).mp c).resolve_right (fun e => b e.1.symm)
  have a := (w j v (D.at_area.mp f)).mpr (.inl l)
  have s := ((w z v (D.at_area.mp g)).mp a).resolve_right (fun e => d e.1.symm)
  have m := (w z u (D.at_area.mp h)).mpr (.inl s)
  have k := (((w i u (D.at_area.mp e)).mp m).resolve_left r).2
  exact k ▸ h

theorem pair_in (hk : 3≤k) (a : Optimal D.A k) (x : t ∈ both D) :
    ∃ i ∈ D.adjacentAreas t, ∃ j ∈ D.adjacentAreas t, i≠j :=
  one_lt_card.mp (by rw [D.area_card];exact (shared_iff hk a).mp x)

theorem is_shared (hk : 3≤k) (a : Optimal D.A k) (x : i ∈ D.adjacentAreas t)
    (y : j ∈ D.adjacentAreas t) (b : i≠j) : t ∈ both D := by
  apply (shared_iff hk a).mpr
  rw [← D.area_card]
  exact one_lt_card.mpr ⟨i,x,j,y,b⟩

namespace Iso

noncomputable def inverse (s : Iso D E) : Iso E D where
  f := s.f.symm
  cells := by intro i;simpa using (s.cells (s.f.symm i)).symm
  edges := by intro i j;simpa using (s.edges (s.f.symm i) (s.f.symm j)).symm

def Along (s : Iso D E) (t : D.Gate) (u : E.Gate) :=
  ∀ i, i ∈ D.adjacentAreas t ↔ s.f i ∈ E.adjacentAreas u

variable {s : Iso D E}

theorem Along.flip (h : s.Along t u) : s.inverse.Along u t := by
  intro j
  simpa only [inverse,Equiv.apply_symm_apply] using (h (s.f.symm j)).symm

theorem clique (s : Iso D E) (x : i ∈ D.adjacentAreas t) (y : j ∈ D.adjacentAreas t)
    (b : i≠j) (v : s.f i ∈ E.adjacentAreas u) (w : s.f j ∈ E.adjacentAreas u) :
    ∀ z ∈ D.adjacentAreas t, s.f z ∈ E.adjacentAreas u := by
  intro z l
  by_cases h : i=z
  · exact h ▸ v
  by_cases g : j=z
  · exact g ▸ w
  exact triangle v w (s.f.injective.ne b)
    ((s.edges _ _).mp ⟨h,t,x,l⟩) ((s.edges _ _).mp ⟨g,t,y,l⟩)

theorem aligned (s : Iso D E) (x : i ∈ D.adjacentAreas t)
    (y : j ∈ D.adjacentAreas t) (b : i≠j) (v : s.f i ∈ E.adjacentAreas u)
    (w : s.f j ∈ E.adjacentAreas u) : s.Along t u := by
  intro z
  refine ⟨s.clique x y b v w z,fun m => ?_⟩
  have r (a : D.Area) : s.inverse.f (s.f a)=a := s.f.symm_apply_apply _
  simpa only [r] using s.inverse.clique v w (s.f.injective.ne b)
    (t:=u) (u:=t) (by rw [r];exact x) (by rw [r];exact y) (s.f z) m

theorem match_gate (s : Iso D E) (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) (x : t ∈ both D) :
    ∃ u ∈ both E, s.Along t u := by
  obtain ⟨i,v,j,w,d⟩ := pair_in hk a x
  obtain ⟨f,u,p,q⟩ := (s.edges i j).mp ⟨d,t,v,w⟩
  exact ⟨u,is_shared hn b p q f,s.aligned v w d p q⟩

theorem Along.unique {v : E.Gate} (r : s.Along t u) (h : s.Along t v)
    (hk : 3≤k) (a : Optimal D.A k) (x : t ∈ both D) : u=v := by
  obtain ⟨i,p,j,q,b⟩ := pair_in hk a x
  exact single_port (s.f.injective.ne b) ((r _).mp p) ((r _).mp q) ((h _).mp p) ((h _).mp q)

end Iso

end Skeleton

end Hex.Honey.Books
