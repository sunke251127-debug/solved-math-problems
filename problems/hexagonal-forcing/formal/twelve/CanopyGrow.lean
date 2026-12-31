import CanopyWalk

/-! The first star and one unused hub at a time suffice. At the end the exact population forces every position in the construction to be distinct. -/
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


def AdjacentNew (D : World) (r : D.Area) (S : List D.Area) :=
  ∃ i ∈ D.hubSet r, i ∉ S ∧ ∃ j ∈ S, j ∈ D.downstream i

theorem Walk.closed (a : Walk D r n S L) (s : D.Rooted r)
    (h : ¬AdjacentNew D r S) : ∀ i, i ∈ S := by
  have step {i j t} (m : i ∈ S) (p : t ∈ D.joint i) (q : t ∈ D.joint j) : j ∈ S := by
    by_cases e : i=j
    · exact e ▸ m
    rcases s.pair_flow p q e with d|d
    · obtain ⟨v,_,_,j'⟩ := a.reached s m j
        ((D.at_downstream s.binary).mpr ⟨Ne.symm e,t,p,q,d.1⟩)
      exact List.mem_of_getElem? j'
    by_contra y
    have l : i ∈ D.downstream j := (D.at_downstream s.binary).mpr ⟨e,t,q,p,d.2⟩
    have b := ((s.on_arrow l).1).resolve_left (show j≠r from fun x => y (x.symm ▸ a.root))
    exact h ⟨j,b,y,i,m,l⟩
  intro i
  apply D.all_linked (fun t => t ∈ S) _ r (mem_univ _) a.root i (mem_univ _)
  intro u _ v _ t l m
  exact ⟨fun e => step e l m,fun e => step e m l⟩

theorem Walk.visit (a : Walk D r n S L) (c : Center D k r)
    (h : n<(D.hubSet r).card) : ∃ T M, Walk D r (n+1) T M := by
  have w : AdjacentNew D r S := by
    by_contra x
    have e : S.toFinset=univ :=
      eq_univ_of_forall fun i => List.mem_toFinset.mpr (a.closed c.rooted x i)
    have b := List.toFinset_card_le (l:=S)
    rw [e,card_univ] at b
    have := a.lengths.1
    have := c.count
    omega
  obtain ⟨i,t,v,j,m,y⟩ := w
  obtain ⟨l,g⟩ := card_eq_one.mp (show ((D.downstream i).erase j).card=1 by
    rw [card_erase_of_mem y,(c.rooted.hub_out c.many t).1])
  have b : D.downstream i={j,l} := by rw [← g,insert_erase y]
  obtain ⟨p,u,q⟩ := List.mem_iff_getElem.mp m
  have p' : S[p]?=some j := by rw [List.getElem?_eq_getElem u,q]
  exact ⟨_,_,a.next t v p' b⟩

theorem Center.grow (c : Center D k r) (h : n≤(D.hubSet r).card) :
    ∃ S L, Walk D r n S L := by
  induction n with
  | zero => exact ⟨_,_,.initial⟩
  | succ n ih =>
    obtain ⟨S,L,a⟩ := ih (by omega)
    exact a.visit c h

theorem Center.complete (c : Center D k r) :
    ∃ S L, Walk D r (D.hubSet r).card S L ∧ S.toFinset=univ ∧ S.Nodup := by
  obtain ⟨S,L,a⟩ := c.grow (le_refl _)
  have v : S.toFinset ∩ D.hubSet r = D.hubSet r :=
    eq_of_subset_of_card_le inter_subset_right a.used
  have full : S.toFinset=univ := by
    apply eq_univ_of_forall
    intro i
    refine List.mem_toFinset.mpr (a.closed c.rooted ?_ i)
    rintro ⟨j,m,y,_⟩
    exact y (List.mem_toFinset.mp (mem_inter.mp (v.symm ▸ m)).1)
  refine ⟨S,L,a,full,?_⟩
  apply Multiset.coe_nodup.mp
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change S.toFinset.card=S.length
  rw [full,card_univ,a.lengths.1,c.count]

end Canopy

end Hex.Honey.Books
