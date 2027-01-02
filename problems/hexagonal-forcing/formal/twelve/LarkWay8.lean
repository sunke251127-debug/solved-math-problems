import LarkFace
import ReedSeven

/-! Every system of type 8 is assembled from the anchored centre and its two ordered sides. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Reed
open World Grow Grow.Saddle.Gauge
variable {D : World} {A : Finset Pt} {Z T : Stock}

theorem inside8 (h : OfTree 8 D.A) (right : RightEight T)
    (routes : OnStock (Venue add6 T Z 2 1) grid5) : Within Z D.A := by
  have a := h.1
  obtain ⟨P,v⟩ := h.2.2 D rfl
  have b : D.Binary := all_binary (x:=sheet 8) a ⟨P,v⟩ (by decide +kernel)
  obtain ⟨j,e⟩ := P.full 1 (by decide +kernel)
  have m := state_at (x:=sheet 8) P v a j
  rw [e] at m
  have rates : (D.figures j).q=5 ∧ 2≤D.target j := by
    obtain ⟨_,_,z,o,_⟩ := (state_iff (D:=D) (i:=j) (c:=8) (d:=2) (b:=1)
      (q:=5) (v:=1) a).mp m
    unfold demand gap at z
    exact ⟨o,by omega⟩
  obtain ⟨i,f⟩ := P.full 0 (by decide +kernel)
  have c := state_at (x:=sheet 8) P v a i
  rw [f] at c
  have std := Trio.standard_of (c:=2) a c
  obtain ⟨t,xt,ct,bt,kt⟩ := Trio.edge_of (K:=(sheet 8).2) P v e f
    (s:=[(0,1),(1,0)]) (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨l₀,z⟩ := P.full 3 (by decide +kernel)
  have w := state_at (x:=sheet 8) P v a l₀
  rw [z] at w
  obtain ⟨p,k⟩ := read_plate (c:=15) (n:=1) (w:=0) (l:=8) a w
  obtain ⟨t₀,q₀,x₀,_⟩ := direct (K:=(sheet 8).2) P a v f z
    (s:=[(0,1),(3,0)]) (b:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ne := Trio.strip_ne P xt q₀ (1,0) (by decide) (by decide)
  have d : i≠j := fun g => by have := f.symm.trans ((congrArg P.idx g).trans e);omega
  have o : l₀≠j := fun g => by have := z.symm.trans ((congrArg P.idx g).trans e);omega
  obtain ⟨x,px,kx⟩ := bend8 a std ct bt kt x₀ ne p k d o
  obtain ⟨l,u,yu,y,qy,byy⟩ := Trio.get_tip (L:=(sheet 8).2) P a v e
    (s:=[(1,1),(2,0)]) (m:=2) (w:=1) (n:=6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have sep := Trio.strip_ne P yu xt (1,1) (by decide) (by decide)
  have g : D.Rates j u t 2 1 :=
    ⟨rates.2,y.joint,x.link,sep,fun _ => byy rfl,by simp⟩
  have side : D.FaceSide j u add6 (D.wing j l u) := Trio.six_face a y qy
  have r := through a b x y sep side (right a b x px) (by
    rw [(D.clip_counts (by decide) a j).2.2.1 rates.1,
      (D.clip_counts (by decide) a l).2.2.2 qy,kx,formula]
    decide)
  have f : Within grid5 (D.clip j) := by
    have l := D.region_list (by decide) a.2.2.1 a.2.2.2 j
    unfold Region.listed at l
    exact D.matched_loose (by decide) a rates.1 (by have := rates.1;omega) (by decide) loose3 gridRun5
  obtain ⟨E,n,r₀⟩ := f
  exact routes _ n D a g r r₀

theorem covers8 (right : RightEight T) (routes : OnStock (Venue add6 T Z 2 1) grid5)
    (A : Finset Pt) (h : OfTree 8 A) : Within Z A := by
  obtain ⟨M,m⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,m⟩
  exact inside8 (D:=D) h right routes

end Books.Reed
end Hex.Honey
