import CanopyLists
import CanopyGrow
import FrameRelabel

/-! Reading the visited positions as area numbers gives exactly the weighted contacts, including their orientation. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Canopy
open Estuary
variable {r u v : D.Area} {w : List ℕ} {S : List D.Area} {n m z : ℕ}
variable {L : List (ℕ × ℕ)} {p : ℕ}


def strip (e : ℕ × ℕ) : Strip := [(e.1,1),(e.2,0)]

def program (a : Program) : Frame := (a.1,a.2.map strip)

theorem positioned (h : S.Nodup) (l : ∀ i, i ∈ S) :
    ∃ P : Numbering D (values S), ∀ ⦃p i⦄, S[p]?=some i → P.idx i=p := by
  have d := List.nodup_iff_injective_get.mp h
  choose f g using fun i => List.mem_iff_get.mp (l i)
  let P : Numbering D (values S) :=
    { idx := fun i => (f i).val
      inj := by
        intro x y b
        have z : f x=f y := Fin.ext b
        rw [← g x,z,g]
      loc := by
        intro i
        rw [values,List.length_map]
        exact (f i).isLt
      full := by
        intro j e
        rw [values,List.length_map] at e
        let v : Fin S.length := ⟨j,e⟩
        exact ⟨S.get v,congrArg Fin.val (d (g (S.get v)))⟩
      cell := by
        intro i
        rw [atSize,values,List.getElem?_map,List.getElem?_eq_getElem (f i).isLt]
        exact congrArg (fun z : D.Area => z.val.card) (g i) }
  refine ⟨P,?_⟩
  intro p i r
  obtain ⟨e,y⟩ := List.getElem?_eq_some_iff.mp r
  exact congrArg Fin.val (d (show S.get (f i)=S.get ⟨p,e⟩ from (g i).trans y.symm))

theorem edge_record (s : D.Rooted r) (P : Numbering D w)
    (p : t ∈ D.joint i) (q : t ∈ D.joint j) (h : i≠j)
    (e : D.valence i t=0) (f : D.valence j t=1) :
    record P t=stripKey (strip (P.idx i,P.idx j)) := by
  rw [record,D.neighbours_of s.binary p q h,
    Finset.insert_val_of_notMem (by simp [h]),Finset.singleton_val,
    Multiset.map_cons,Multiset.map_singleton]
  simp only [World.debit,e,f]
  rfl

theorem Walk.contains (a : Walk D r n S L) (s : D.Rooted r)
    (l : ∀ i, i ∈ S) (P : Numbering D (values S))
    (b : ∀ ⦃p i⦄, S[p]?=some i → P.idx i=p) (x : 2≤D.numRegion t) :
    record P t ∈ stack (L.map strip) := by
  have v {i j} (p : t ∈ D.joint i) (q : t ∈ D.joint j) (h : i≠j)
      (e : D.valence i t=0) (f : D.valence j t=1) :
      record P t ∈ stack (L.map strip) := by
    obtain ⟨y,m,d,g⟩ := a.reached s (l i) j
      ((D.at_downstream s.binary).mpr ⟨Ne.symm h,t,p,q,e⟩)
    rw [edge_record s P p q h e f,b d,b g]
    exact Multiset.mem_map.mpr ⟨_,Multiset.mem_coe.mpr (List.mem_map.mpr ⟨y,m,rfl⟩),rfl⟩
  obtain ⟨i,p,j,q,h⟩ := one_lt_card.mp
    (show 1<(D.adjacentAreas t).card by rw [D.area_card];exact x)
  have p' := D.at_joint.mpr ⟨D.at_area.mp p,x⟩
  have q' := D.at_joint.mpr ⟨D.at_area.mp q,x⟩
  rcases s.pair_flow p' q' h with g|g
  · exact v p' q' h g.1 g.2
  exact v q' p' h.symm g.2 g.1

theorem Center.contacts (c : Center D k r) : (both D).card+1=Fintype.card D.Area := by
  have l : Lower (OrderStates D.le) k := c.opt.2.2.1 ▸ D.firm (witness_iff D.A)
  have h := (D.fork_count c.low l (D.clean_min c.opt.2.2.1 c.opt.2.2.2).2.1).1
  have e : D.forks 3=∅ := by
    apply eq_empty_of_forall_notMem
    intro t m
    have g := c.rooted.binary t
    rw [D.area_card,(D.at_fork 3).mp m] at g
    omega
  rw [both,e,empty_union]
  rw [e,card_empty] at h
  omega

theorem Walk.realized (a : Walk D r n S L) (c : Center D k r)
    (e : S.toFinset=univ) (h : S.Nodup) :
    Realizes D (program (values S,L)) := by
  have l (i) : i ∈ S := List.mem_toFinset.mp (by rw [e];exact mem_univ i)
  obtain ⟨P,b⟩ := positioned h l
  refine ⟨P,Eq.symm ?_⟩
  change actualBook P=stack (L.map strip)
  have v : (actualBook P).Nodup := by
    apply Multiset.Nodup.map_on _ (both D).nodup
    intro t m u _ y
    exact inject_gate P ((shared_iff c.low c.opt).mp m) y
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset v).mpr
    intro x m
    obtain ⟨t,q,rfl⟩ := Multiset.mem_map.mp m
    exact a.contains c.rooted l P b ((shared_iff c.low c.opt).mp q)
  rw [actualBook,Multiset.card_map,← Finset.card_def,stack,Multiset.card_map,
    Multiset.coe_card,List.length_map]
  have x := List.toFinset_card_of_nodup h
  rw [e,card_univ] at x
  have := c.contacts
  have := a.lengths.2
  omega

end Canopy

end Hex.Honey.Books
