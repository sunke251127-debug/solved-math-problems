import CliffPath
import TrioSeventeen
import CliffOut26
import CliffFringe26n0

/-! Every order-ten system on tree 26 is covered by the ordered 29- and 37-cell sides. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Reed
open World Grow Grow.Saddle.Gauge
variable {D : World} {A : Finset Pt} {Z : Stock}

theorem inside26 (h : OfTree 26 D.A)
    (routes : OnStock (Venue CliffOut26.stock addW Z 3 0) Grow.matchList) : Within Z D.A := by
  have a := h.1
  obtain ⟨P,v⟩ := h.2.2 D rfl
  have b : D.Binary := all_binary (x:=sheet 26) a ⟨P,v⟩ (by decide +kernel)
  obtain ⟨j,e⟩ := P.full 2 (by decide +kernel)
  have m := state_at (x:=sheet 26) P v a j
  rw [e] at m
  obtain ⟨_,amount,w,arity,zero⟩ := (state_iff (D:=D) (i:=j) (c:=10) (d:=2) (b:=0)
    (q:=6) (v:=0) a).mp m
  have rate : 3≤D.target j := by unfold demand gap at w;omega
  obtain ⟨i,f⟩ := P.full 1 (by decide +kernel)
  have c := state_at (x:=sheet 26) P v a i
  rw [f] at c
  have std := Trio.standard_of (c:=2) a c
  obtain ⟨t,xt,ct,bt,kt⟩ := Trio.edge_of (K:=(sheet 26).2) P v e f
    (s:=[(1,1),(2,0)]) (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨l,u₁,z₁,x₁,q₁,_⟩ := Trio.get_tip (L:=(sheet 26).2) P a v f
    (s:=[(1,1),(4,0)]) (m:=4) (w:=1) (n:=6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ne := Trio.strip_ne P xt z₁ (2,0) (by decide) (by decide)
  have d : i≠j := fun g => by have := f.symm.trans ((congrArg P.idx g).trans e);omega
  have o : l≠j := by
    rintro rfl
    rw [x₁.own,card_singleton] at amount
    contradiction
  obtain ⟨x⟩ := Trio.bend_of a std ct bt kt x₁ ne q₁ (by decide) d o
  obtain ⟨i',f'⟩ := P.full 0 (by decide +kernel)
  have c' := state_at (x:=sheet 26) P v a i'
  rw [f'] at c'
  obtain ⟨u,yu,cu,bu,ku⟩ := Trio.edge_of (K:=(sheet 26).2) P v e f'
    (s:=[(0,1),(2,0)]) (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨l',u',z',x',q',_⟩ := Trio.get_tip (L:=(sheet 26).2) P a v f'
    (s:=[(0,1),(3,0)]) (m:=3) (w:=1) (n:=6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ne' := Trio.strip_ne P yu z' (2,0) (by decide) (by decide)
  have d' : i'≠j := fun g => by have := f'.symm.trans ((congrArg P.idx g).trans e);omega
  have o' : l'≠j := by
    rintro rfl
    rw [x'.own,card_singleton] at amount
    contradiction
  have sep := Trio.strip_ne P yu xt (0,1) (by decide) (by decide)
  have g : D.Rates j u t 3 0 := ⟨rate,cu,x.link,sep,by simp,by simp⟩
  obtain ⟨_,n,_,p,_⟩ := (state_iff (D:=D) (i:=i') (c:=1) (d:=2) (b:=2)
    (q:=2) (v:=2) a).mp c'
  have j₂ : D.joint i'={u,u'} := by
    symm
    exact eq_of_subset_of_card_le
      (insert_subset bu (singleton_subset_iff.mpr x'.joint)) (by simp [n,ne'])
  let y : D.FarLeg j u := ⟨i',l',u',cu,bu,x',o',d',ne',j₂,ku⟩
  have m₁ := y.tiny_inner a p q' CliffFringe26n0_ok
  have m₂ : y.cells.card=27 := by
    rw [(y.sizes (by decide) a).2]
    change (D.clip i').card+(D.clip l').card=27
    rw [(D.clip_counts (by decide) a _).1 p,(D.clip_counts (by decide) a _).2.2.2 q']
  have r₀ := join_both a b x y sep arity m₂ m₁ CliffOut26.checked
  obtain ⟨E,hE,fit⟩ := match_six (D.optimal_compact (by decide) a j) arity zero
  exact routes _ hE D a g r₀ fit

theorem covers26 (routes : OnStock (Venue CliffOut26.stock addW Z 3 0) Grow.matchList)
    (A : Finset Pt) (h : OfTree 26 A) : Within Z A := by
  obtain ⟨M,m⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,m⟩
  exact inside26 (D:=D) h routes

end Books.Reed
end Hex.Honey
