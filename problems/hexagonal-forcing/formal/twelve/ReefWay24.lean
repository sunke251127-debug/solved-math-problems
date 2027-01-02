import ReedVenue
import TrioSeventeen
import ShortFork
import ReefRoute
import ReefSpan

/-! Recover the marked centre and all branches of row 24 directly from its incidence tree. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Reed
open World Grow Grow.Saddle.Gauge
variable {D : World} {A : Finset Pt} {Z : Stock}

theorem inside24 (h : OfTree 24 D.A)
    (routes : OnStock (Reef.Route Z) Grow.matchList) : Within Z D.A := by
  have a := h.1
  obtain ⟨P,v⟩ := h.2.2 D rfl
  have b : D.Binary := all_binary (x:=sheet 24) a ⟨P,v⟩ (by decide +kernel)
  obtain ⟨j,e⟩ := P.full 2 (by decide +kernel)
  have m := state_at (x:=sheet 24) P v a j
  rw [e] at m
  obtain ⟨_,amount,w,arity,zero⟩ := (state_iff (D:=D) (i:=j) (c:=10) (d:=3) (b:=2)
    (q:=6) (v:=0) a).mp m
  have rate : 2≤D.target j := by unfold demand gap at w;omega
  obtain ⟨i,f⟩ := P.full 1 (by decide +kernel)
  have c := state_at (x:=sheet 24) P v a i
  rw [f] at c
  have std := Trio.standard_of (c:=2) a c
  obtain ⟨t,xt,ct,bt,kt⟩ := Trio.edge_of (K:=(sheet 24).2) P v e f
    (s:=[(1,1),(2,0)]) (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨l,u₁,z₁,x₁,q₁,_⟩ := Trio.get_tip (L:=(sheet 24).2) P a v f
    (s:=[(1,1),(3,0)]) (m:=3) (w:=1) (n:=6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ne := Trio.strip_ne P xt z₁ (2,0) (by decide) (by decide)
  have d : i≠j := fun g => by have := f.symm.trans ((congrArg P.idx g).trans e);omega
  have o : l≠j := by
    rintro rfl
    rw [x₁.own,card_singleton] at amount
    contradiction
  obtain ⟨x⟩ := Trio.bend_of a std ct bt kt x₁ ne q₁ (by decide) d o
  obtain ⟨r,u,yu,y,qy,dy⟩ := Trio.get_tip (L:=(sheet 24).2) P a v e
    (s:=[(2,1),(4,0)]) (m:=4) (w:=1) (n:=6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨r',u',zu,z,qz,dz⟩ := Trio.get_tip (L:=(sheet 24).2) P a v e
    (s:=[(0,0),(2,1)]) (m:=0) (w:=1) (n:=2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have g : D.TripleRate j t u u' 2 false :=
    ⟨rate,x.link,fun h => (Bool.false_ne_true h).elim,dy rfl,dz rfl,
      Trio.strip_ne P xt yu (2,0) (by decide) (by decide),
      Trio.strip_ne P xt zu (2,0) (by decide) (by decide),
      Trio.strip_ne P yu zu (4,0) (by decide) (by decide)⟩
  obtain ⟨E,hE,fit⟩ := match_six (D.optimal_compact (by decide) a j) arity zero
  exact routes _ hE D a g (attached24 a b x y z g arity qy qz) fit

theorem covers24 (routes : OnStock (Reef.Route Z) Grow.matchList) (A : Finset Pt)
    (h : OfTree 24 A) : Within Z A := by
  obtain ⟨M,m⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,m⟩
  exact inside24 (D:=D) h routes

end Books.Reed
end Hex.Honey
