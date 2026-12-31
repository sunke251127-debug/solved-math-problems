import ContactRoster

/-! A pair of the areas cannot be an isolated component. This weak form of connectivity will also rule out repeated terminals in the short lists. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Classical
variable {D : World} {w : List ℕ} {i j : D.Area} {t u : D.Gate}
variable (P : Numbering D w)

theorem touches (m : t ∈ D.joint i) : i ∈ D.adjacentAreas t :=
  D.at_area.mpr (D.at_joint.mp m).1

theorem exit_pair (a : Optimal D.A 10) (h : D.numRegion t=2) :
    ∃ u ∈ both D, (∃ i ∈ D.adjacentAreas u, i ∈ D.adjacentAreas t) ∧
      ∃ j ∈ D.adjacentAreas u, j ∉ D.adjacentAreas t := by
  by_contra none
  have step {i j} {u : D.Gate} (p : u ∈ D.joint i) (q : u ∈ D.joint j)
      (m : i ∈ D.adjacentAreas t) : j ∈ D.adjacentAreas t :=
    by_contra (fun y => none ⟨u,(mem_both a).mpr (D.at_joint.mp p).2,
      ⟨i,touches p,m⟩,⟨j,touches q,y⟩⟩)
  have c : (D.adjacentAreas t).card=2 := (D.area_card t).trans h
  obtain ⟨i,m⟩ := card_pos.mp (show 0<(D.adjacentAreas t).card by omega)
  have p : (univ : Finset D.Area) ⊆ D.adjacentAreas t :=
    fun j y => D.all_linked (fun x => x ∈ D.adjacentAreas t)
      (fun _ _ _ _ _ s f => ⟨step s f,step f s⟩) i (mem_univ _) m j y
  have b := card_le_card p
  rw [card_univ] at b
  have z := how_many D a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at z
  omega

variable {s : Strip} {L : Ledger}

theorem hit_iff (e : stripKey s=record P t) (i : D.Area) :
    P.idx i ∈ s.map Prod.fst ↔ i ∈ D.adjacentAreas t := by
  have f : (s.map Prod.fst : Multiset ℕ)=(D.adjacentAreas t).val.map P.idx := by
    rw [← Multiset.map_coe,← show stripKey s=(s : Multiset Entry) from rfl,e,
      record,Multiset.map_map]
    rfl
  rw [← Multiset.mem_coe,f,Multiset.mem_map]
  simp [P.inj.eq_iff]

theorem found_iff (b : stack L=actualBook P) (s : Strip) :
    (∃ r ∈ L, stripKey r=stripKey s) ↔
    ∃ t ∈ both D, record P t=stripKey s := by
  rw [← mem_stack,b,actualBook,Multiset.mem_map]
  simp only [Finset.mem_val]

theorem from_gate (b : stack L=actualBook P) (m : t ∈ both D) :
    ∃ s ∈ L, stripKey s=record P t := by
  rw [← mem_stack,b,actualBook]
  exact Multiset.mem_map.mpr ⟨t,m,rfl⟩

theorem from_strip (b : stack L=actualBook P) (m : s ∈ L) :
    ∃ t ∈ both D, stripKey s=record P t := by
  obtain ⟨t,p,e⟩ := (found_iff P b s).mp ⟨s,m,rfl⟩
  exact ⟨t,p,e.symm⟩

end Hex.Honey.Books
