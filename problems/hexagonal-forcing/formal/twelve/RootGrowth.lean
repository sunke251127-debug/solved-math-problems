import RootGraft

/-! Growing from an exceptional area. Each new ordinary hub uses an old parent and adds exactly one sink. The parent list records every excess incidence. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {D : World} {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {U V W : Finset D.Area} {p x y z : D.Area} {L : List D.Area}
structure Growth (r : D.Area) (U V : Finset D.Area) (L : List D.Area) : Prop where
  root : D.Rooted r
  hub : U ⊆ D.hubSet r
  sink : V ⊆ D.sinkSet r
  start : D.downstream r ⊆ V
  closed : ∀ i ∈ U, D.downstream i ⊆ insert r V
  count : ∀ i, ((insert r U).filter fun j => i ∈ D.downstream j).card =
    (if i ∈ V then 1 else 0) + L.count i

theorem Rooted.seed (s : D.Rooted r) : Growth r ∅ (D.downstream r) [] := by
  refine ⟨s,empty_subset _,s.root_out,Subset.rfl,by simp,?_⟩
  intro i
  rw [filter_insert]
  by_cases a : i ∈ D.downstream r <;> simp [a]

namespace Growth
variable (w : Growth r U V L) (g : Graft r V h p x)
include w g

theorem new_hub : h ∉ U := fun m => g.different (w.closed _ m) rfl

omit w in
theorem base_ne : p≠x := by
  rintro rfl
  exact g.fresh ((mem_insert.mp g.base).resolve_left (D.in_sinkSet.mp g.tip).1)

theorem increase (i : D.Area) :
    ((insert r (insert h U)).filter fun j => i ∈ D.downstream j).card =
      (if i ∈ insert x V then 1 else 0) + (p::L).count i := by
  have b : h ∉ insert r U := by
    simp only [mem_insert, not_or]
    exact ⟨(D.in_hubSet.mp g.hub).1,w.new_hub g⟩
  have t : h ∉ (insert r U).filter (fun j => i ∈ D.downstream j) :=
    fun m => b (mem_filter.mp m).1
  rw [insert_comm,filter_insert]
  by_cases a : i=p
  · subst i
    rw [if_pos (by rw [g.pair];simp),card_insert_of_notMem t,w.count]
    simp [base_ne g]
    omega
  by_cases e : i=x
  · subst i
    rw [if_pos (by rw [g.pair];simp),card_insert_of_notMem t,w.count]
    simp [g.fresh,Ne.symm a]
    omega
  rw [if_neg (by rw [g.pair];simp [a,e]),w.count]
  simp [Ne.symm a,e]

theorem add : Growth r (insert h U) (insert x V) (p::L) := by
  refine ⟨w.root,insert_subset g.hub w.hub,insert_subset g.tip w.sink,
    Subset.trans w.start (subset_insert ..),?_,w.increase g⟩
  intro i a
  rcases mem_insert.mp a with rfl|a
  · rw [g.pair]
    have f := g.base
    simp only [mem_insert] at f
    intro j b
    simp only [mem_insert,mem_singleton] at b ⊢
    rcases b with rfl|rfl <;> tauto
  exact Subset.trans (w.closed i a) (insert_subset_insert _ (subset_insert ..))

omit g in
theorem can_grow (n : 1<Fintype.card D.Area) (m : V.card<(D.sinkSet r).card) :
    ∃ h p x, Graft r V h p x := w.root.grow_sink n w.start w.sink m

end Growth

end Hex.Honey.World
