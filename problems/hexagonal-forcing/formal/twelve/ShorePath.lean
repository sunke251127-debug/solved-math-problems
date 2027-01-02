import ShoreChain
import NinthDesk
import GridRun4

/-! The two thirty-five-cell additions exhaust the board. Only the finite test for a two-pin, four-port centre remains. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

open Grow Charge
variable {u : D.Gate} {Z : Stock}

theorem chain_side (a : Optimal D.A 10) (z : D.Binary) (x : D.Leg j t 0 D.StandardSix) :
    D.FaceSide j t addW x.cells := by
  refine ⟨x.away z,?_⟩
  intro c F s o
  have w := six_leaf D (by decide) a x.edge.own x.leaf.1
  exact x.in_frame z (D.trim_optimal (by decide) a t) o
    (x.represents (by decide) a w add6_checked spurW) addW_checked

theorem both_chains (a : Optimal D.A 10) (z : D.Binary)
    (x : D.Leg j t 0 D.StandardSix) (y : D.Leg j u 0 D.StandardSix)
    (ne : t≠u) (c : (D.clip j).card=14) : D.TwoSides j t u addW addW := by
  obtain ⟨w,m⟩ := x.sizes (by decide) a
  obtain ⟨r,n⟩ := y.sizes (by decide) a
  refine ⟨x.cells,y.cells,?_,chain_side a z x,chain_side a z y,x.separate y z ne⟩
  symm
  apply eq_of_subset_of_card_le
    (union_subset (union_subset (D.clip_card (D.optimal_compact (by decide) a j)).1 w) r)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨y.clear z,(x.separate y z ne).disj⟩),
    card_union_of_disjoint (x.clear z),m,n,c,a.2.2.2,formula]
  decide

def LongRoute (Z : Stock) (A : List Pt) : Prop :=
  ∀ (D : World) ⦃j : D.Area⦄ ⦃t u : D.Gate⦄,
    Optimal D.A 10 → D.Rates j t u 2 0 → D.TwoSides j t u addW addW →
    Congruent A.toFinset (D.clip j) → Within Z D.A

theorem path_in (h : Exhibits D.A (sheet 30)) (p : OnStock (LongRoute Z) grid4) :
    Within Z D.A := by
  have hk : 3≤10 := by decide
  have b := h.2.2 D rfl
  have z := all_binary h.1 b (by decide +kernel)
  obtain ⟨j,g⟩ := state_exists b h.1 (r:=2) (by decide)
  have code : state D j=(6,2,0,4,2) := g
  obtain ⟨n,m,r,q,d⟩ := (state_iff h.1).mp code
  obtain ⟨t,xt,u,yu,ne⟩ := one_lt_card.mp (show 1<(D.joint j).card by omega)
  obtain ⟨x⟩ := chain30 h n z xt
  obtain ⟨y⟩ := chain30 h n z yu
  have f := D.region_list hk h.1.2.2.1 h.1.2.2.2 j
  unfold Region.listed at f
  have e := (D.clip_card (D.optimal_compact hk h.1 j)).2
  have sz : (D.clip j).card=14 := by omega
  have l := both_chains h.1 z x y ne sz
  rw [demand,gap] at r
  have o : D.Rates j t u 2 0 := ⟨by omega,xt,yu,ne,by simp,by simp⟩
  obtain ⟨C,v,w⟩ := D.matched_loose hk h.1 q (by omega) (by decide) loose2 gridRun4
  exact p C v D h.1 o l w

theorem covers_long (p : OnStock (LongRoute Z) grid4) :
    ∀ A, Exhibits A (sheet 30) → Within Z A := by
  intro A h
  obtain ⟨M,b⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,b⟩
  exact path_in (D:=D) h p

end Hex.Honey.Books
