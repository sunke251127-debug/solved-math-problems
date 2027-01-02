import LarkFace
import ReedSeven
import TrioSeventeen

/-! Every system of type 9 is assembled from the anchored centre and its two ordered sides. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Reed
open World Grow Grow.Saddle.Gauge
variable {D : World} {A : Finset Pt} {Z T : Stock}

theorem inside9 (h : OfTree 9 D.A) (right : RightEight T)
    (routes : OnStock (Venue add5 T Z 3 0) Grow.matchList) : Within Z D.A := by
  have a := h.1
  obtain ⟨P,v⟩ := h.2.2 D rfl
  have b : D.Binary := all_binary (x:=sheet 9) a ⟨P,v⟩ (by decide +kernel)
  obtain ⟨j,e⟩ := P.full 2 (by decide +kernel)
  have m := state_at (x:=sheet 9) P v a j
  rw [e] at m
  have rates : (D.figures j).q=6 ∧ (D.figures j).D=0 ∧ 3≤D.target j := by
    obtain ⟨_,_,z,o,h⟩ := (state_iff (D:=D) (i:=j) (c:=10) (d:=2) (b:=0)
      (q:=6) (v:=0) a).mp m
    unfold demand gap at z
    exact ⟨o,h,by omega⟩
  obtain ⟨i,f⟩ := P.full 0 (by decide +kernel)
  have c := state_at (x:=sheet 9) P v a i
  rw [f] at c
  have std := Trio.standard_of (c:=2) a c
  obtain ⟨t,xt,ct,bt,kt⟩ := Trio.edge_of (K:=(sheet 9).2) P v e f
    (s:=[(0,1),(2,0)]) (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨l₀,z⟩ := P.full 3 (by decide +kernel)
  have w := state_at (x:=sheet 9) P v a l₀
  rw [z] at w
  obtain ⟨p,k⟩ := read_plate (c:=15) (n:=1) (w:=0) (l:=8) a w
  obtain ⟨t₀,q₀,x₀,_⟩ := direct (K:=(sheet 9).2) P a v f z
    (s:=[(0,1),(3,0)]) (b:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ne := Trio.strip_ne P xt q₀ (2,0) (by decide) (by decide)
  have d : i≠j := fun g => by have := f.symm.trans ((congrArg P.idx g).trans e);omega
  have o : l₀≠j := fun g => by have := z.symm.trans ((congrArg P.idx g).trans e);omega
  obtain ⟨x,px,kx⟩ := bend8 a std ct bt kt x₀ ne p k d o
  obtain ⟨l,u,yu,y,qy,byy⟩ := Trio.get_tip (L:=(sheet 9).2) P a v e
    (s:=[(1,1),(2,0)]) (m:=1) (w:=0) (n:=5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have sep := Trio.strip_ne P yu xt (1,1) (by decide) (by decide)
  have g : D.Rates j u t 3 0 :=
    ⟨rates.2.2,y.joint,x.link,sep,by simp,by simp⟩
  have side : D.FaceSide j u add5 (D.wing j l u) :=
    D.leaf_side (D.trim_optimal (by decide) a u) y (five_leaf D (by decide) a y.own qy) add5_checked
  have r := through a b x y sep side (right a b x px) (by
    rw [(D.clip_counts (by decide) a j).2.2.2 rates.1,
      (D.clip_counts (by decide) a l).2.2.1 qy,kx,formula]
    decide)
  have f : Within Grow.matchList (D.clip j) :=
    match_six (D.optimal_compact (by decide) a j) rates.1 rates.2.1
  obtain ⟨E,n,r₀⟩ := f
  exact routes _ n D a g r r₀

theorem covers9 (right : RightEight T) (routes : OnStock (Venue add5 T Z 3 0) Grow.matchList)
    (A : Finset Pt) (h : OfTree 9 A) : Within Z A := by
  obtain ⟨M,m⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,m⟩
  exact inside9 (D:=D) h right routes

end Books.Reed
end Hex.Honey
