import SkeletonGraph
import EstuaryList

/-! Transport the region side of a cut first, then recover all terminal vertices on that side, including the private ones. -/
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


namespace Iso
variable {s : Iso D E} {U : Finset D.Gate} {V : Finset D.Area}

theorem Along.rebuild (h : s.Along t u) (x : i ∈ D.adjacentAreas t)
    (c : D.IsCut i t U V) :
    ∃ W, E.IsCut (s.f i) u W (V.image s.f) := by
  let W := insert u ((V.image s.f).biUnion fun j => E.split.neighbors j)
  refine ⟨W,mem_insert_self ..,?_,?_⟩
  · simpa using c.2.1
  intro z y e
  obtain ⟨j,rfl⟩ := s.f.surjective z
  constructor
  · intro b
    rcases mem_insert.mp b with rfl|b
    · have l := ((h j).mpr (E.at_area.mpr e))
      exact ((c.2.2 j _ (D.at_area.mp l)).mp c.1).imp
        (fun p => mem_image_of_mem _ p) (fun q => ⟨congrArg s.f q.1,rfl⟩)
    obtain ⟨v,w,r⟩ := mem_biUnion.mp b
    obtain ⟨l,m,rfl⟩ := mem_image.mp w
    by_cases q : j=l
    · subst j
      exact .inl (mem_image_of_mem _ m)
    obtain ⟨_,a,p,g⟩ := (s.edges j l).mpr
      ⟨s.f.injective.ne q,y,E.at_area.mpr e,E.at_area.mpr r⟩
    have z := (c.2.2 l a (D.at_area.mp g)).mpr (.inl m)
    rcases (c.2.2 j a (D.at_area.mp p)).mp z with v|⟨rfl,rfl⟩
    · exact .inl (mem_image_of_mem _ v)
    exact .inr ⟨rfl,single_port (s.f.injective.ne q) (E.at_area.mpr e) (E.at_area.mpr r)
      ((h _).mp x) ((h _).mp g)⟩
  rintro (p|⟨_,rfl⟩)
  · exact mem_insert_of_mem (mem_biUnion.mpr ⟨_,p,e⟩)
  exact mem_insert_self ..

theorem mass (s : Iso D E) (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) (j : D.Area) :
    E.massAt (s.f j)=D.massAt j := by
  rw [massAt,massAt,← (labels D hk a j).2.1,← (labels E hn b (s.f j)).2.1,s.cells]

theorem Along.volume (h : s.Along t u) (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) (x : i ∈ D.adjacentAreas t)
    (c : D.IsCut i t U V) :
    ∃ W, E.IsCut (s.f i) u W (V.image s.f) ∧
      (E.sectionCells W (V.image s.f)).card=(D.sectionCells U V).card := by
  obtain ⟨W,d⟩ := h.rebuild x c
  refine ⟨W,d,?_⟩
  rw [E.section_volume hn b ((h _).mp x) d,D.section_volume hk a x c,
    sum_image s.f.injective.injOn]
  exact congrArg (·+2) (sum_congr rfl fun j _ => s.mass hk a hn b j)

theorem Along.carry (h : s.Along t u) (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) (x : i ∈ D.adjacentAreas t)
    (v : Holds D i t m) : Holds E (s.f i) u m := by
  obtain ⟨U,V,c,rfl⟩ := v
  obtain ⟨W,d,r⟩ := h.volume hk a hn b x c
  exact ⟨W,_,d,r⟩

theorem Along.sides (h : s.Along t u) (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) (x : i ∈ D.adjacentAreas t) :
    Holds D i t m ↔ Holds E (s.f i) u m := by
  refine ⟨h.carry hk a hn b x,fun v => ?_⟩
  simpa only [inverse,Equiv.symm_apply_apply] using
    h.flip.carry hn b hk a ((h _).mp x) v

theorem Along.areas (h : s.Along t u) :
    (D.adjacentAreas t).image s.f=E.adjacentAreas u := by
  ext j
  obtain ⟨i,rfl⟩ := s.f.surjective j
  simpa using h i

theorem Along.arity (h : s.Along t u) : D.numRegion t=E.numRegion u := by
  rw [← D.area_card,← E.area_card,← h.areas,card_image_of_injective _ s.f.injective]

end Iso

end Skeleton

end Hex.Honey.Books
