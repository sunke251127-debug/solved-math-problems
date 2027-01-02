import SplitHighGraph

/-! Deleting both ends of an edge or deleting just one endpoint when it
dominates a neighbour. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


variable {F : Fam α}

/-- The same deletion shortens both the global cover and every
surviving witness. -/
structure Drop (E F : Fam α) : Prop where
  sub : F ⊆ E
  shorten : ∀ R : Finset α, Meets (E \ F) R → ∃ x ∈ R, ∀ e ∈ F, ∀ y ∈ e, y ∈ R →
    ∃ z ∈ e, z ∈ R.erase x

theorem Drop.lower (d : Drop E F) (q : Bounded E T m t c) :
    ∃ S : Finset α, Bounded F S m (t-1) c := by
  have cov := (hit_as_pairs q.graph.shape)
  obtain ⟨x,xm,a⟩ := d.shorten T (cov.down sdiff_subset)
  have ht := q.size
  have eq := card_erase_add_one xm
  refine ⟨T.erase x,⟨?_,fun e p => q.graph.positive e (d.sub p),?_⟩,
    by omega,fun e p => q.cap e (d.sub p)⟩
  · intro e p
    obtain ⟨y,ye,ym⟩ := cov _ (d.sub p)
    obtain ⟨z,ze,zu⟩ := a _ p _ ye ym
    exact ⟨(q.graph.shape e (d.sub p)).1,z,zu,ze⟩
  · intro e p
    obtain ⟨B,bc,n,w⟩ := q.graph.tests _ (d.sub p)
    have sm : E \ F ⊆ E.erase e := by
      intro g b
      obtain ⟨h,m⟩ := mem_sdiff.mp b
      exact mem_erase.mpr ⟨fun r => m (r.symm ▸ p),h⟩
    obtain ⟨u,um,s⟩ := d.shorten B (w.down sm)
    have len := card_erase_add_one um
    refine ⟨B.erase u,by omega,n.mono_right (erase_subset _ _),?_⟩
    intro f r
    obtain ⟨v,pf⟩ := mem_erase.mp r
    obtain ⟨y,ye,yb⟩ := w _ (mem_erase.mpr ⟨v,d.sub pf⟩)
    exact s _ pf _ ye yb

def discard (E : Fam α) (A : Finset α) := E.filter (fun e => Disjoint e A)
def starless (E : Fam α) (v : α) := discard E {v}

theorem outside (p : e ∈ discard E A) : e ∈ E ∧ Disjoint e A := mem_filter.mp p

theorem lost (w : x ∈ A) : x ∉ supp (discard E A) := by
  intro h
  obtain ⟨e,p,u⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (outside p).2 u w

theorem pair_drop (m : e ∈ E) (h : e.Nonempty) : Drop E (discard E e) := by
  refine ⟨filter_subset _ _,fun R hit => ?_⟩
  have z : e ∉ discard E e := fun p =>
    h.ne_empty (disjoint_self.mp (outside p).2)
  obtain ⟨x,xe,xm⟩ := hit _ (mem_sdiff.mpr ⟨m,z⟩)
  refine ⟨x,xm,fun f fm y ye ym => ⟨y,ye,mem_erase.mpr ⟨?_,ym⟩⟩⟩
  exact fun n => disjoint_left.mp (outside fm).2 ye (n.symm ▸ xe)

def Dominates (E : Fam α) (v a : α) :=
  a ∈ nbr E v ∧ nbr E a ⊆ insert v (nbr E v)

theorem star_drop (c : PairCover E T) (p : Dominates E v a) :
    Drop E (starless E v) := by
  refine ⟨filter_subset _ _,fun R hit => ?_⟩
  by_cases n : v ∈ R
  · refine ⟨v,n,fun e m y ye ym => ⟨y,ye,mem_erase.mpr ⟨?_,ym⟩⟩⟩
    exact fun h => disjoint_left.mp (outside m).2 ye (mem_singleton.mpr h)
  have sub : nbr E v ⊆ R := by
    intro x xm
    have bad : {v,x} ∉ starless E v := fun h =>
      disjoint_left.mp (outside h).2 (by simp : v ∈ ({v,x} : Finset α)) (by simp)
    obtain ⟨y,ye,ym⟩ := hit _ (mem_sdiff.mpr ⟨adjacent.mp xm,bad⟩)
    exact mem_singleton.mp ((mem_insert.mp ye).resolve_left (fun e => n (e ▸ ym))) ▸ ym
  refine ⟨a,sub p.1,fun e m y ye ym => ?_⟩
  by_cases h : y=a
  · subst y
    obtain ⟨z,ze,eq⟩ := pair_at c (outside m).1 ye
    have u : z ∈ nbr E a := adjacent.mpr (eq ▸ (outside m).1)
    have vz : z ≠ v := fun h => disjoint_left.mp (outside m).2 ze (mem_singleton.mpr h)
    exact ⟨z,ze,mem_erase.mpr ⟨(distinct c (adjacent.mp u)).symm,
      sub ((mem_insert.mp (p.2 u)).resolve_left vz)⟩⟩
  · exact ⟨y,ye,mem_erase.mpr ⟨h,ym⟩⟩

end Screening.Split.High
