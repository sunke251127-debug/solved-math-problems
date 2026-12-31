import RootFlow

/-! The unit of slack can be located using only port counts and the unoriented tree. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k n : ℕ}

def AdjArea (i j : D.Area) : Prop :=
  j≠i ∧ ∃ t ∈ D.joint i, t ∈ D.joint j

def RootTest (i : D.Area) : Prop :=
  ((D.figures i).q=4 ∧ (D.joint i).card=4) ∨
  ((D.figures i).q=6 ∧ ∃ j l, j≠l ∧ D.AdjArea i j ∧ D.AdjArea i l ∧
      (D.figures j).q=6 ∧ (D.figures l).q=6) ∨
  (D.figures i).q=8

theorem arrow_adj (b : D.Binary) (m : j ∈ D.downstream i) : D.AdjArea i j := by
  obtain ⟨n,t,l,g,_⟩ := (D.at_downstream b).mp m
  exact ⟨n,t,l,g⟩

theorem adj_arrows (b : D.Binary) (a : D.AdjArea i j) :
    j ∈ D.downstream i ∨ j ∈ D.upstream i := by
  obtain ⟨n,t,l,g⟩ := a
  by_cases z : D.valence i t=0
  · exact .inl ((D.at_downstream b).mpr ⟨n,t,l,g,z⟩)
  exact .inr ((D.at_upstream b).mpr ⟨n,t,l,g,z⟩)

namespace Rooted
variable {D} (s : D.Rooted r)
include s

theorem six_next (m : i ∈ D.sinkSet r) (u : D.AdjArea i j)
    (q : (D.figures j).q=6) : j=r := by
  rcases D.adj_arrows s.binary u with h|h
  · rw [s.sink_out m] at h
    exact (notMem_empty j h).elim
  refine (s.on_arrow (s.reverse_flow.mp h)).1.resolve_right fun b => ?_
  have := (D.atHub.mp (D.in_hubSet.mp b).2).1
  omega

theorem ordinary_no_test (p : 1<Fintype.card D.Area) (u : i≠r) :
    ¬D.RootTest i := by
  by_cases h : i ∈ D.hubs
  · obtain ⟨y,w⟩ := s.hub_out p (D.in_hubSet.mpr ⟨u,h⟩)
    have z := (D.joint_degree i).1
    rw [y,w,card_empty] at z
    have := (D.atHub.mp h).1
    unfold RootTest
    omega
  have m := D.in_sinkSet.mpr ⟨u,h⟩
  have := (s.six u h).1
  rintro (a|⟨_,j,l,n,x,y,v,w⟩|a)
  · omega
  · exact n ((s.six_next m x v).trans (s.six_next m y w).symm)
  omega

end Rooted

theorem gap_test (p : 0<n) (a : Optimal D.A (4*n+4)) (i : D.Area) :
    D.gap i=1 ↔ D.RootTest i := by
  constructor
  · intro g
    obtain ⟨s,_,_,_,_,_⟩ := D.one_root p a g
    rcases D.root_degrees p a g with ⟨q,_,d,_⟩|⟨q,_,_,e,_⟩|⟨q,_⟩
    · exact .inl ⟨q,d⟩
    · obtain ⟨j,l,b,y⟩ := card_eq_two.mp e
      have f {v} (u : v ∈ D.downstream i) : D.AdjArea i v ∧ (D.figures v).q=6 := by
        obtain ⟨d,h⟩ := D.in_sinkSet.mp (s.root_out u)
        exact ⟨D.arrow_adj s.binary u,(s.six d h).1⟩
      have u := f (show j ∈ D.downstream i by rw [y];simp)
      have v := f (show l ∈ D.downstream i by rw [y];simp)
      exact .inr (.inl ⟨q,j,l,b,u.1,v.1,u.2,v.2⟩)
    exact .inr (.inr q)
  intro h
  obtain ⟨r,g,_⟩ := D.unique_gap a
  obtain ⟨s,c,_⟩ := D.one_root p a g
  by_cases m : i=r
  · exact m.symm ▸ g
  exact (s.ordinary_no_test (by omega) m h).elim

end Hex.Honey.World
