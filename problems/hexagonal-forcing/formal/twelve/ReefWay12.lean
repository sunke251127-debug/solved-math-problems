import ReedVenue
import TrioSeventeen
import ShortFork
import GridRun7
import SixPairs

/-! Recover the marked centre and all branches of row 12 directly from its incidence tree. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Reed
open World Grow Grow.Saddle.Gauge
variable {D : World} {A : Finset Pt} {Z : Stock}

theorem inside12 (h : OfTree 12 D.A)
    (routes : OnStock (Venue add6 addW Z 3 1) grid7) : Within Z D.A := by
  have a := h.1
  obtain ⟨P,v⟩ := h.2.2 D rfl
  have b : D.Binary := all_binary (x:=sheet 12) a ⟨P,v⟩ (by decide +kernel)
  obtain ⟨j,e⟩ := P.full 3 (by decide +kernel)
  have m := state_at (x:=sheet 12) P v a j
  rw [e] at m
  obtain ⟨_,amount,w,arity,_⟩ := (state_iff (D:=D) (i:=j) (c:=13) (d:=2) (b:=1)
    (q:=7) (v:=1) a).mp m
  have rate : 3≤D.target j := by unfold demand gap at w;omega
  obtain ⟨i,f⟩ := P.full 0 (by decide +kernel)
  have c := state_at (x:=sheet 12) P v a i
  rw [f] at c
  have std := Trio.standard_of (c:=2) a c
  obtain ⟨t,xt,ct,bt,kt⟩ := Trio.edge_of (K:=(sheet 12).2) P v e f
    (s:=[(0,1),(3,0)]) (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨l,u₁,z₁,x₁,q₁,_⟩ := Trio.get_tip (L:=(sheet 12).2) P a v f
    (s:=[(0,1),(1,0)]) (m:=1) (w:=1) (n:=6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ne := Trio.strip_ne P xt z₁ (3,0) (by decide) (by decide)
  have d : i≠j := fun g => by have := f.symm.trans ((congrArg P.idx g).trans e);omega
  have o : l≠j := by
    rintro rfl
    rw [x₁.own,card_singleton] at amount
    contradiction
  obtain ⟨x⟩ := Trio.bend_of a std ct bt kt x₁ ne q₁ (by decide) d o
  obtain ⟨r,u,yu,y,qy,dy⟩ := Trio.get_tip (L:=(sheet 12).2) P a v e
    (s:=[(2,0),(3,1)]) (m:=2) (w:=1) (n:=6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have sep := Trio.strip_ne P yu xt (3,1) (by decide) (by decide)
  have g : D.Rates j u t 3 1 := ⟨rate,y.joint,x.link,sep,fun _ => dy rfl,by simp⟩
  have s := (D.more_sizes (by decide) a j).2.1 arity
  have r₀ := through a b x y sep (Trio.six_face a y qy) (full_face a b x) (by
    rw [s.1,(D.clip_counts (by decide) a _).2.2.2 qy,
      (D.clip_counts (by decide) a _).2.2.2 x.leaf,formula]
    decide)
  obtain ⟨E,hE,fit⟩ := D.matched_loose (by decide) a arity s.2 (by decide) loose6 gridRun7
  exact routes _ hE D a g r₀ fit

theorem covers12 (routes : OnStock (Venue add6 addW Z 3 1) grid7) (A : Finset Pt)
    (h : OfTree 12 A) : Within Z A := by
  obtain ⟨M,m⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,m⟩
  exact inside12 (D:=D) h routes

end Books.Reed
end Hex.Honey
