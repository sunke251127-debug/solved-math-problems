import CliffPath
import TrioSeventeen
import CliffOut11
import SixPairs

/-! Every order-ten system on tree 11 is covered by the ordered 29- and 37-cell sides. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Reed
open World Grow Grow.Saddle.Gauge
variable {D : World} {A : Finset Pt} {Z : Stock}

theorem inside11 (h : OfTree 11 D.A)
    (routes : OnStock (Venue CliffOut11.stock addW Z 3 0) Grow.matchList) : Within Z D.A := by
  have a := h.1
  obtain ⟨P,v⟩ := h.2.2 D rfl
  have b : D.Binary := all_binary (x:=sheet 11) a ⟨P,v⟩ (by decide +kernel)
  obtain ⟨j,e⟩ := P.full 1 (by decide +kernel)
  have m := state_at (x:=sheet 11) P v a j
  rw [e] at m
  obtain ⟨_,amount,w,arity,zero⟩ := (state_iff (D:=D) (i:=j) (c:=10) (d:=2) (b:=0)
    (q:=6) (v:=0) a).mp m
  have rate : 3≤D.target j := by unfold demand gap at w;omega
  obtain ⟨i,f⟩ := P.full 0 (by decide +kernel)
  have c := state_at (x:=sheet 11) P v a i
  rw [f] at c
  have std := Trio.standard_of (c:=2) a c
  obtain ⟨t,xt,ct,bt,kt⟩ := Trio.edge_of (K:=(sheet 11).2) P v e f
    (s:=[(0,1),(1,0)]) (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨l,u₁,z₁,x₁,q₁,_⟩ := Trio.get_tip (L:=(sheet 11).2) P a v f
    (s:=[(0,1),(2,0)]) (m:=2) (w:=1) (n:=6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ne := Trio.strip_ne P xt z₁ (1,0) (by decide) (by decide)
  have d : i≠j := fun g => by have := f.symm.trans ((congrArg P.idx g).trans e);omega
  have o : l≠j := by
    rintro rfl
    rw [x₁.own,card_singleton] at amount
    contradiction
  obtain ⟨x⟩ := Trio.bend_of a std ct bt kt x₁ ne q₁ (by decide) d o
  obtain ⟨r,u,yu,y,qy,_⟩ := Trio.get_tip (L:=(sheet 11).2) P a v e
    (s:=[(1,0),(3,1)]) (m:=3) (w:=0) (n:=7) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have sep := Trio.strip_ne P yu xt (3,1) (by decide) (by decide)
  have g : D.Rates j u t 3 0 := ⟨rate,y.joint,x.link,sep,by simp,by simp⟩
  have side : D.FaceSide j u CliffOut11.stock (D.wing j r u) :=
    D.leaf_side (D.trim_optimal (by decide) a u) y
      (D.seven_branch (by decide) a y.own qy) CliffOut11.checked
  have r₀ := through a b x y sep side (full_face a b x) (by
    rw [(D.clip_counts (by decide) a _).2.2.2 arity,((D.more_sizes (by decide) a r).2.1 qy).1,
      (D.clip_counts (by decide) a _).2.2.2 x.leaf,formula];decide)
  obtain ⟨E,hE,fit⟩ := match_six (D.optimal_compact (by decide) a j) arity zero
  exact routes _ hE D a g r₀ fit

theorem covers11 (routes : OnStock (Venue CliffOut11.stock addW Z 3 0) Grow.matchList)
    (A : Finset Pt) (h : OfTree 11 A) : Within Z A := by
  obtain ⟨M,m⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,m⟩
  exact inside11 (D:=D) h routes

end Books.Reed
end Hex.Honey
