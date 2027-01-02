import WrenPath

/-! Read the two sides of type 19 from the incidence tree of an arbitrary order-ten minimizer. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Reed
open World Grow Grow.Saddle.Gauge
variable {D : World} {A : Finset Pt} {Z : Stock}

theorem inside19 (h : OfTree 19 D.A)
    (routes : OnStock (Venue addV addW Z 4 0) grid8) : Within Z D.A := by
  have a := h.1
  obtain ⟨P,v⟩ := h.2.2 D rfl
  have b : D.Binary := all_binary (x:=sheet 19) a ⟨P,v⟩ (by decide +kernel)
  obtain ⟨j,e⟩ := P.full 4 (by decide +kernel)
  have m := state_at (x:=sheet 19) P v a j
  rw [e] at m
  obtain ⟨rate,q,n,H⟩ := full_eight a m
  obtain ⟨i,f⟩ := P.full 2 (by decide +kernel)
  have c := state_at (x:=sheet 19) P v a i
  rw [f] at c
  have std := Trio.standard_of (c:=2) a c
  obtain ⟨t,xt,ct,bt,kt⟩ := Trio.edge_of (K:=(sheet 19).2) P v e f
    (s:=[(2,1),(4,0)]) (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨l,u₁,z₁,x₁,q₁,_⟩ := Trio.get_tip (L:=(sheet 19).2) P a v f
    (s:=[(2,1),(3,0)]) (m:=3) (w:=1) (n:=6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ne := Trio.strip_ne P xt z₁ (4,0) (by decide) (by decide)
  have d : i≠j := fun g => by have := f.symm.trans ((congrArg P.idx g).trans e);omega
  have o : l≠j := fun g => by rw [g,q] at q₁;contradiction
  obtain ⟨x⟩ := Trio.bend_of a std ct bt kt x₁ ne q₁ (by decide) d o
  obtain ⟨i',f'⟩ := P.full 1 (by decide +kernel)
  have c' := state_at (x:=sheet 19) P v a i'
  rw [f'] at c'
  have std' := Trio.standard_of (c:=2) a c'
  obtain ⟨u,yu,cu,bu,ku⟩ := Trio.edge_of (K:=(sheet 19).2) P v e f' (s:=[(1,1),(4,0)])
    (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨i₀,u₀,k₀,x₀,q₀,_⟩ := Trio.get_tip (L:=(sheet 19).2) P a v f'
    (s:=[(0,0),(1,1)]) (m:=0) (w:=1) (n:=2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ne' := Trio.strip_ne P yu k₀ (4,0) (by decide) (by decide)
  have d' : i'≠j := fun g => by have := f'.symm.trans ((congrArg P.idx g).trans e);omega
  have o' : i₀≠j := fun g => by rw [g,q] at q₀;contradiction
  obtain ⟨y⟩ := Trio.bend_of a std' cu bu ku x₀ ne' q₀ (by decide) d' o'
  have sep := Trio.strip_ne P yu xt (1,1) (by decide) (by decide)
  have g : D.Rates j u t 4 0 := ⟨rate,y.link,x.link,sep,by simp,by simp⟩
  have w := paired_six a b y x sep n
  obtain ⟨E,y₀,r₀⟩ := H
  exact routes _ y₀ D a g w r₀

theorem covers19 (routes : OnStock (Venue addV addW Z 4 0) grid8)
    (A : Finset Pt) (h : OfTree 19 A) : Within Z A := by
  obtain ⟨M,m⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,m⟩
  exact inside19 (D:=D) h routes

end Books.Reed
end Hex.Honey
