import StripMenu

/-! A single ordered enumeration of each of the two sets of shared terminals. The combined multiset contains the full weighted incidence tree. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Classical
variable {D : World} {w : List ℕ} {i j : D.Area} {t u : D.Gate}
variable (P : Numbering D w)

noncomputable def both (D : World) := D.forks 3 ∪ D.forks 2

theorem mem_both (a : Optimal D.A 10) : t ∈ both D ↔ 2≤D.numRegion t := by
  have z := (D.six_cells (by decide) a.2.2.1 a.2.2.2 t).1
  rw [both,mem_union,D.at_fork,D.at_fork]
  omega

theorem together (D : World) : (both D).val=(D.forks 3).val+(D.forks 2).val := by
  have h : Disjoint (D.forks 3) (D.forks 2) := by
    apply disjoint_left.mpr
    intro t l r
    have := (D.at_fork 3).mp l
    have := (D.at_fork 2).mp r
    omega
  rw [both,← disjUnion_eq_union _ _ h]
  rfl

noncomputable def actualBook (P : Numbering D w) := (both D).val.map (record P)

include P in
theorem len_eq : w.length=Fintype.card D.Area := by
  let f : D.Area → Fin w.length := fun i => ⟨P.idx i,P.loc i⟩
  have v : Function.Bijective f := by
    refine ⟨fun _ _ e => P.inj (congrArg Fin.val e),?_⟩
    intro y
    obtain ⟨i,z⟩ := P.full y.val y.isLt
    exact ⟨i,Fin.ext z⟩
  rw [Fintype.card_congr (Equiv.ofBijective f v),Fintype.card_fin]

theorem assembly (a : Optimal D.A 10) :
    ∃ n ∈ [0,1], ∃ L ∈ allBooks w n, stack L=actualBook P := by
  have l : Lower (OrderStates D.le) 10 := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have x := (D.fork_count (by decide) l (D.clean_min a.2.2.1 a.2.2.2).2.1).1
  obtain ⟨B,m,f⟩ := many_strips P a 2 (by decide)
  obtain ⟨T,y,g⟩ := many_strips P a 3 (by decide)
  have k := at_most_one D a
  have z : w.length-1-2*(D.forks 3).card=(D.forks 2).card := by
    rw [len_eq P];omega
  refine ⟨(D.forks 3).card,?_,T++B,List.mem_flatMap.mpr
    ⟨T,y,List.mem_map.mpr ⟨B,?_,rfl⟩⟩,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  · rwa [runs,z]
  rw [stack_append,f,g,actualBook,together,Multiset.map_add]

end Hex.Honey.Books
