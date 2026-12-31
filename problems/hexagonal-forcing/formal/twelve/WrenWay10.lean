import WrenPath

/-! Read the two sides of type 10 from the incidence tree of an arbitrary order-ten minimizer. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Reed
open World Grow Grow.Saddle.Gauge
variable {D : World} {A : Finset Pt} {Z : Stock}

theorem inside10 (h : OfTree 10 D.A)
    (routes : OnStock (Venue add5 addW Z 4 0) grid8) : Within Z D.A := by
  have a := h.1
  obtain ⟨P,v⟩ := h.2.2 D rfl
  have b : D.Binary := all_binary (x:=sheet 10) a ⟨P,v⟩ (by decide +kernel)
  obtain ⟨j,e⟩ := P.full 3 (by decide +kernel)
  have m := state_at (x:=sheet 10) P v a j
  rw [e] at m
  obtain ⟨rate,q,n,H⟩ := full_eight a m
  obtain ⟨i,f⟩ := P.full 0 (by decide +kernel)
  have c := state_at (x:=sheet 10) P v a i
  rw [f] at c
  have std := Trio.standard_of (c:=2) a c
  obtain ⟨t,xt,ct,bt,kt⟩ := Trio.edge_of (K:=(sheet 10).2) P v e f
    (s:=[(0,1),(3,0)]) (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨l,u₁,z₁,x₁,q₁,_⟩ := Trio.get_tip (L:=(sheet 10).2) P a v f
    (s:=[(0,1),(2,0)]) (m:=2) (w:=1) (n:=6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ne := Trio.strip_ne P xt z₁ (3,0) (by decide) (by decide)
  have d : i≠j := fun g => by have := f.symm.trans ((congrArg P.idx g).trans e);omega
  have o : l≠j := fun g => by rw [g,q] at q₁;contradiction
  obtain ⟨x⟩ := Trio.bend_of a std ct bt kt x₁ ne q₁ (by decide) d o
  obtain ⟨r,u,yu,y,qy,_⟩ := Trio.get_tip (L:=(sheet 10).2) P a v e
    (s:=[(1,1),(3,0)]) (m:=1) (w:=0) (n:=5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have sep := Trio.strip_ne P yu xt (1,1) (by decide) (by decide)
  have g : D.Rates j u t 4 0 := ⟨rate,y.joint,x.link,sep,by simp,by simp⟩
  have side : D.FaceSide j u add5 (D.wing j r u) :=
    D.leaf_side (D.trim_optimal (by decide) a u) y (five_leaf D (by decide) a y.own qy) add5_checked
  have w := through a b x y sep side (full_face a b x) (by
    rw [n,(D.clip_counts (by decide) a _).2.2.1 qy,
      (D.clip_counts (by decide) a _).2.2.2 x.leaf,formula];decide)
  obtain ⟨E,y₀,r₀⟩ := H
  exact routes _ y₀ D a g w r₀

theorem covers10 (routes : OnStock (Venue add5 addW Z 4 0) grid8)
    (A : Finset Pt) (h : OfTree 10 A) : Within Z A := by
  obtain ⟨M,m⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,m⟩
  exact inside10 (D:=D) h routes

end Books.Reed
end Hex.Honey
