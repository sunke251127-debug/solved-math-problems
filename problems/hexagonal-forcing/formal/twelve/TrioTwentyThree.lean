import ShoreSix
import PairTree
import TrioLink
import TrioRoute

/-! Recover the small leaf at the remote end of the marked two-area arm. Every drawing of type 23 has this presentation. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Trio
open World Grow Grow.Saddle.Gauge Grow.Saddle.Gauge.Trio
variable {D : World} {A : Finset Pt} {Z : Stock}

theorem twenty_three_in (h : OfTree 23 D.A)
    (routes : OnStock (Route3 addV Z 2 false) Grow.matchList) : Within Z D.A := by
  have a := h.1
  obtain ⟨P,v⟩ := h.2.2 D rfl
  obtain ⟨j,e⟩ := P.full 2 (by decide +kernel)
  have m := state_at (x:=sheet 23) P v a j
  rw [e] at m
  have rates : (D.figures j).q=6 ∧ (D.figures j).D=0 ∧ 2≤D.target j := by
    obtain ⟨_,_,z,o,d⟩ := (state_iff (D:=D) (i:=j) (c:=10) (d:=3) (b:=2)
      (q:=6) (v:=0) a).mp m
    unfold demand gap at z
    exact ⟨o,d,by omega⟩
  have b : D.Binary := all_binary (x:=sheet 23) a ⟨P,v⟩ (by decide +kernel)
  obtain ⟨i,f⟩ := P.full 1 (by decide +kernel)
  have c := state_at (x:=sheet 23) P v a i
  rw [f] at c
  have std : D.StandardHub i := standard_of (c:=2) a c
  obtain ⟨t,xt,ct,bt,kt⟩ := edge_of (K:=(sheet 23).2) P v e f (s:=[(1,1),(2,0)])
    (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨i₀,u₀,k₀,x₀,q₀,_⟩ := get_tip (L:=(sheet 23).2) P a v f
    (s:=[(0,0),(1,1)]) (m:=0) (w:=1) (n:=2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ne := strip_ne P xt k₀ (2,0) (by decide) (by decide)
  have d : i≠j := fun g => by have := f.symm.trans ((congrArg P.idx g).trans e);omega
  have o : i₀≠j := fun g => by rw [g,rates.1] at q₀;contradiction
  obtain ⟨x⟩ := bend_of a std ct bt kt x₀ ne q₀ (by decide) d o
  obtain ⟨l,u,yu,y,qy,byy⟩ := get_tip (L:=(sheet 23).2) P a v e
    (s:=[(2,1),(3,0)]) (m:=3) (w:=1) (n:=6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨r,w,zw,z,qz,bz⟩ := get_tip (L:=(sheet 23).2) P a v e
    (s:=[(2,1),(4,0)]) (m:=4) (w:=1) (n:=6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have rate : D.TripleRate j t u w 2 false :=
    ⟨rates.2.2,x.link,fun u => (Bool.false_ne_true u).elim,byy rfl,bz rfl,
      strip_ne P xt yu (2,0) (by decide) (by decide),
      strip_ne P xt zw (2,0) (by decide) (by decide),
      strip_ne P yu zw (3,0) (by decide) (by decide)⟩
  have e : Within Grow.matchList (D.clip j) := by
    exact match_six (D.optimal_compact (by decide) a j) rates.1 rates.2.1
  obtain ⟨E,n,r⟩ := e
  exact routes _ n D a rate (spanV a b x y z rate rates.1 qy qz) r

theorem covers23 (routes : OnStock (Route3 addV Z 2 false) Grow.matchList) (A : Finset Pt)
    (h : OfTree 23 A) : Within Z A := by
  obtain ⟨M,m⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,m⟩
  exact twenty_three_in (D:=D) h routes

end Books.Trio
end Hex.Honey
