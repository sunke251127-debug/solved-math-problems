import SixteenPartition

/-! Rooted growth. A regular hub must join the reached sinks to a new sink until all sinks have been reached. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {D : World} {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

variable {V : Finset D.Area} {x p : D.Area}

/-- The new hub has precisely the old endpoint p and the new endpoint x. -/
structure Graft (r : D.Area) (V : Finset D.Area) (h p x : D.Area) : Prop where
  hub : h ∈ D.hubSet r
  tip : x ∈ D.sinkSet r
  fresh : x ∉ V
  base : p ∈ insert r V
  pair : D.downstream h={p,x}

namespace Rooted
variable (s : D.Rooted r)
include s

theorem seal_sinks (start : D.downstream r ⊆ V) (inside : V ⊆ D.sinkSet r)
    (stop : ∀ h ∈ D.hubSet r, ∀ p ∈ insert r V, p ∈ D.downstream h →
      D.downstream h ⊆ insert r V) : D.sinkSet r ⊆ V := by
  let W := insert r V
  let F (i : D.Area) := i ∈ W ∨ ∃ p ∈ W, p ∈ D.downstream i
  have atRoot : r ∈ W := mem_insert_self ..
  have reaches {i j : D.Area} (e : i ∈ D.downstream j) (a : F i) : i ∈ W := by
    rcases (s.on_arrow e).2 with hi|hi
    · exact hi.symm ▸ atRoot
    rcases a with u|⟨p,_,b⟩
    · exact u
    rw [s.sink_out hi] at b
    exact (notMem_empty _ b).elim
  have step {i j : D.Area} (u : F i) (v : D.AdjArea i j) : F j := by
    rcases D.adj_arrows s.binary v with a|a
    · left
      rcases (s.on_arrow a).1 with h|h
      · rw [h] at a
        exact mem_insert_of_mem (start a)
      rcases u with b|⟨p,k,c⟩
      · rcases mem_insert.mp b with f|f
        · exact ((D.in_hubSet.mp h).1 f).elim
        exact ((D.in_sinkSet.mp (inside f)).2 (D.in_hubSet.mp h).2).elim
      exact stop i h p k c a
    have t := s.reverse_flow.mp a
    exact .inr ⟨i,reaches t u,t⟩
  intro j m
  have z : F j := by
    apply D.all_linked F _ r (mem_univ _) (.inl atRoot) j (mem_univ _)
    intro i _ l _ t x y
    by_cases e : l=i
    · rw [e]
    exact ⟨fun b => step b ⟨e,t,x,y⟩,fun b => step b ⟨Ne.symm e,t,y,x⟩⟩
  rcases z with x|⟨p,_,b⟩
  · exact (mem_insert.mp x).resolve_left (D.in_sinkSet.mp m).1
  rw [s.sink_out m] at b
  exact (notMem_empty _ b).elim

theorem grow_sink (n : 1<Fintype.card D.Area)
    (start : D.downstream r ⊆ V) (inside : V ⊆ D.sinkSet r)
    (more : V.card<(D.sinkSet r).card) :
    ∃ h p x, Graft r V h p x := by
  by_contra stuck
  apply more.not_ge
  apply card_le_card
  apply s.seal_sinks start inside
  intro h u p v w x e
  by_contra b
  have y : x≠r ∧ x ∉ V := by simpa using b
  have j := (s.on_arrow e).2.resolve_left y.1
  have l : p≠x := by rintro rfl; exact b v
  have a : D.downstream h={p,x} := by
    symm
    apply eq_of_subset_of_card_le
    · intro i f
      rcases mem_insert.mp f with rfl|f
      · exact w
      rw [mem_singleton] at f
      exact f.symm ▸ e
    rw [(s.hub_out n u).1,card_pair l]
  exact stuck ⟨h,p,x,u,j,y.2,v,a⟩

end Rooted

theorem Graft.different (a : Graft r V h p x)
    (v : D.downstream i ⊆ insert r V) : h≠i := by
  rintro rfl
  have z := v (show x ∈ D.downstream h by rw [a.pair];simp)
  exact a.fresh ((mem_insert.mp z).resolve_left (D.in_sinkSet.mp a.tip).1)

end Hex.Honey.World
