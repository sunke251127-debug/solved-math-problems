import ReedVenue
import ReedPair

/-! Having read the unique degree-two hub and its outer leaf, the proof at order ten needs only the old five-port centre tables. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Reed
open World Grow Grow.Saddle.Gauge
variable {D : World} {A : Finset Pt} {Z : Stock}

theorem inside7 (h : OfTree 7 D.A)
    (routes : OnStock (Venue addP8 addW Z 2 1) grid5) : Within Z D.A := by
  have a := h.1
  obtain ⟨P,v⟩ := h.2.2 D rfl
  have b : D.Binary := all_binary (x:=sheet 7) a ⟨P,v⟩ (by decide +kernel)
  obtain ⟨j,e⟩ := P.full 1 (by decide +kernel)
  have m := state_at (x:=sheet 7) P v a j
  rw [e] at m
  have rates : (D.figures j).q=5 ∧ 2≤D.target j := by
    obtain ⟨_,_,z,o,_⟩ := (state_iff (D:=D) (i:=j) (c:=8) (d:=2) (b:=1)
      (q:=5) (v:=1) a).mp m
    unfold demand gap at z
    exact ⟨o,by omega⟩
  obtain ⟨i,f⟩ := P.full 0 (by decide +kernel)
  have c := state_at (x:=sheet 7) P v a i
  rw [f] at c
  have std := Books.Trio.standard_of (c:=2) a c
  obtain ⟨t,xt,ct,bt,kt⟩ := Books.Trio.edge_of (K:=(sheet 7).2) P v e f (s:=[(0,1),(1,0)])
    (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨i₀,u₀,k₀,x₀,q₀,_⟩ := Books.Trio.get_tip (L:=(sheet 7).2) P a v f
    (s:=[(0,1),(2,0)]) (m:=2) (w:=1) (n:=6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ne := Books.Trio.strip_ne P xt k₀ (1,0) (by decide) (by decide)
  have d : i≠j := fun g => by have := f.symm.trans ((congrArg P.idx g).trans e);omega
  have o : i₀≠j := fun g => by rw [g,rates.1] at q₀;contradiction
  obtain ⟨x⟩ := Books.Trio.bend_of a std ct bt kt x₀ ne q₀ (by decide) d o
  obtain ⟨l,z⟩ := P.full 3 (by decide +kernel)
  have c := state_at (x:=sheet 7) P v a l
  rw [z] at c
  obtain ⟨p,k⟩ := read_plate (c:=15) (n:=1) (w:=0) (l:=8) a c
  obtain ⟨u,yu,y,w⟩ := direct (K:=(sheet 7).2) P a v e z (s:=[(1,1),(3,0)]) (b:=1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have sep := Books.Trio.strip_ne P yu xt (1,1) (by decide) (by decide)
  have g : D.Rates j u t 2 1 := ⟨rates.2,y.joint,x.link,sep,fun _ => w rfl,by simp⟩
  have r := through a b x y sep (from_eight a y p) (full_face a b x) (by
    rw [(D.clip_counts (by decide) a j).2.2.1 rates.1,k,(D.clip_counts (by decide) a _).2.2.2 x.leaf,formula]
    decide)
  have f : Within grid5 (D.clip j) := by
    have l := D.region_list (by decide) a.2.2.1 a.2.2.2 j
    unfold Region.listed at l
    exact D.matched_loose (by decide) a rates.1 (by have := rates.1;omega) (by decide) loose3 gridRun5
  obtain ⟨E,n,r₀⟩ := f
  exact routes _ n D a g r r₀

theorem covers7 (routes : OnStock (Venue addP8 addW Z 2 1) grid5) (A : Finset Pt)
    (h : OfTree 7 A) : Within Z A := by
  obtain ⟨M,m⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,m⟩
  exact inside7 (D:=D) h routes

end Books.Reed
end Hex.Honey
