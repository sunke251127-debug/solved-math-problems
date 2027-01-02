import TrioSpan
import TrioRoute
import NinthCore
import ShoreSix
import Review5
import PairTree

/-! The three marked contacts and the complete coverage reduction for row 17. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Trio
open World Grow Grow.Saddle.Gauge Grow.Saddle.Gauge.Trio
variable {D : World} {A : Finset Pt} {Z : Stock}

theorem seventeen_in (h : OfTree 17 D.A)
    (routes : OnStock (Route3 add5 Z 2 false) Grow.matchList) : Within Z D.A := by
  have a := h.1
  obtain ⟨P,v⟩ := h.2.2 D rfl
  obtain ⟨j,e⟩ := P.full 1 (by decide +kernel)
  have m := state_at (x:=sheet 17) P v a j
  rw [e] at m
  have rates : (D.figures j).q=6 ∧ (D.figures j).D=0 ∧ 2≤D.target j := by
    obtain ⟨_,_,z,o,d⟩ := (state_iff (D:=D) (i:=j) (c:=10) (d:=3) (b:=2)
      (q:=6) (v:=0) a).mp m
    unfold demand gap at z
    exact ⟨o,d,by omega⟩
  obtain ⟨i,t,xt,x,qx,bx⟩ := get_tip (L:=(sheet 17).2) P a v e
    (s:=[(0,1),(1,0)]) (m:=0) (w:=0) (n:=5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨l,u,yu,y,qy,byy⟩ := get_tip (L:=(sheet 17).2) P a v e
    (s:=[(1,1),(2,0)]) (m:=2) (w:=1) (n:=6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨r,w,zw,z,qz,bz⟩ := get_tip (L:=(sheet 17).2) P a v e
    (s:=[(1,1),(3,0)]) (m:=3) (w:=1) (n:=6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have rate : D.TripleRate j t u w 2 false :=
    ⟨rates.2.2,x.joint,fun u => (Bool.false_ne_true u).elim,byy rfl,bz rfl,
      strip_ne P xt yu (0,1) (by decide) (by decide),
      strip_ne P xt zw (0,1) (by decide) (by decide),
      strip_ne P yu zw (2,0) (by decide) (by decide)⟩
  have f : D.FaceSide j t add5 (D.wing j i t) :=
    D.leaf_side (D.trim_optimal (by decide) a t) x (five_leaf D (by decide) a x.own qx) add5_checked
  have k : (D.clip j).card+(D.clip i).card=40 := by
    rw [(D.clip_counts (by decide) a j).2.2.2 rates.1,(D.clip_counts (by decide) a i).2.2.1 qx]
  have e : Within Grow.matchList (D.clip j) := by
    exact match_six (D.optimal_compact (by decide) a j) rates.1 rates.2.1
  obtain ⟨E,n,r⟩ := e
  exact routes _ n D a rate (span a x y z rate f qy qz k) r

theorem covers17 (routes : OnStock (Route3 add5 Z 2 false) Grow.matchList) (A : Finset Pt)
    (h : OfTree 17 A) : Within Z A := by
  obtain ⟨M,m⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,m⟩
  exact seventeen_in (D:=D) h routes

end Books.Trio
end Hex.Honey
