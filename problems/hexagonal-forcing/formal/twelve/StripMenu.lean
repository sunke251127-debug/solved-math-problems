import TerminalLedger

/-! The lists for binary and ternary terminals cover every possible contact. No choice of an incidence order is imposed on a graph. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Classical
variable {D : World} {w : List ℕ} {i j : D.Area} {t u : D.Gate}
variable (P : Numbering D w)

theorem permitted_strip (a : Optimal D.A 10) (h : 2≤D.numRegion t) {s : Strip}
    (e : stripKey s=record P t) : permitted w (D.numRegion t) s := by
  refine ⟨?_,?_,?_⟩
  · have b := unique_indices P t
    rw [← e,stripKey,Multiset.map_coe] at b
    exact Multiset.coe_nodup.mp b
  · have b := record_sum P a t h
    rwa [← e,stripKey,Multiset.map_coe,Multiset.sum_coe] at b
  intro v
  obtain ⟨i,m,z⟩ := ternary_size a ((D.at_fork 3).mpr v)
  have f : (P.idx i,(D.debit i t).toNat) ∈ record P t :=
    (record_mem P).mpr ⟨i,m,rfl⟩
  rw [← e,stripKey,Multiset.mem_coe] at f
  refine ⟨_,f,?_⟩
  change atSize w (P.idx i) ∈ [1,6,13]
  rwa [P.cell]

theorem represents (a : Optimal D.A 10) (h : 2≤D.numRegion t) :
    ∃ s ∈ alphabet w (D.numRegion t), stripKey s=record P t := by
  obtain ⟨s,l,e⟩ := collect (record_entry P a h)
  rw [record_length] at l
  exact ⟨s,List.mem_filter.mpr ⟨l,decide_eq_true (permitted_strip P a h e)⟩,e⟩

theorem many_strips (a : Optimal D.A 10) (m : ℕ) (h : 2≤m) :
    ∃ L ∈ draw (D.forks m).card (alphabet w m),
      stack L=(D.forks m).val.map (record P) := by
  let b := (D.forks m).val.map (record P)
  have f : ∀ s ∈ b, ∃ l ∈ alphabet w m, stripKey l=s := by
    intro s p
    obtain ⟨t,v,rfl⟩ := Multiset.mem_map.mp p
    have u := (D.at_fork m).mp v
    rw [← u]
    exact represents P a (u.symm ▸ h)
  have c : b.card=(D.forks m).card := Multiset.card_map ..
  rw [← c]
  exact cover stripKey f

end Hex.Honey.Books
