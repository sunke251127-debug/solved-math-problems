import ForkFrame

/-! Extraction of actual oriented branches from a trivalent placement. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace ForkAt
variable {D} (z : D.ForkAt r) {Z : Stock} {A : List Pt} {b : Trio}
    {c : Bool} {F : Chart c}

noncomputable def flip : D.ForkAt r :=
  ⟨z.long,z.right,z.left,z.east,z.west,z.leg,z.eastEdge,z.westEdge,z.eastSix,z.westSix,
    z.rightZero,z.leftZero,z.rt,z.lt,z.split.symm⟩

theorem draw (a : Optimal D.A 12) (m : D.Tree12 r .fork6)
    (e : D.clip r=A.toFinset.image F.f)
    (s : D.Display r z.long F b.1) (p : D.Display r z.left F b.2.1)
    (q : D.Display r z.right F b.2.2) (y : TriJoin Z A b) : Within Z D.A := by
  have hk : 3≤12 := by decide
  have c := m.rooted.binary
  obtain ⟨W,w,o⟩ := D.centre_side12 a c z.leg s
  obtain ⟨X,x,l⟩ := D.wing_in_frame (D.trim_optimal hk a z.left) z.westEdge p
    (six_leaf D hk a z.westEdge.own z.westSix.1) add6_checked
  obtain ⟨Y,h,t⟩ := D.wing_in_frame (D.trim_optimal hk a z.right) z.eastEdge q
    (six_leaf D hk a z.eastEdge.own z.eastSix.1) add6_checked
  have dw : Apart (A.toFinset \ (Seat.cap b.1).toFinset) (turned b.1 W).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← e,← s.2,← o]
    exact z.leg.away c
  have dx : Apart (A.toFinset \ (Seat.cap b.2.1).toFinset) (turned b.2.1 X).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← e,← p.2,← l]
    exact D.wing_far z.westEdge.sep z.westEdge.near z.westEdge.parent
  have dy : Apart (A.toFinset \ (Seat.cap b.2.2).toFinset) (turned b.2.2 Y).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← e,← q.2,← t]
    exact D.wing_far z.eastEdge.sep z.eastEdge.near z.eastEdge.parent
  have d := z.leg.apart_leaf z.westEdge c z.lt
  have f := z.leg.apart_leaf z.eastEdge c z.rt
  have g := z.both
  rw [o,l] at d
  rw [o,t] at f
  rw [l,t] at g
  obtain ⟨B,u,v⟩ := y _ w dw _ x dx _ h dy (Apart.back F d) (Apart.back F f) (Apart.back F g)
  exact ⟨B,u,v.trans ⟨_,F,by rw [z.whole a m,e,o,l,t,image_union,image_union,image_union]⟩⟩

theorem at_route {s t u : Seat} (a : Optimal D.A 12) (m : D.Tree12 r .fork6)
    (e : D.clip r=A.toFinset.image F.f)
    (l : D.Display r z.long F s) (p : D.Display r z.left F t)
    (q : D.Display r z.right F u) (y : UsableTrio A Z s t u) : Within Z D.A := by
  obtain ⟨v,g,h,b,f,j⟩ := y
  have i : D.clip r=A.toFinset.image (F.comp g.chart).f := by
    change D.clip r=A.toFinset.image (F.f ∘ g.chart.f)
    have w := same_iff.mp b
    rw [map_list] at w
    rw [e,← image_image,funext g.action,w]
  rcases j with ⟨x,y⟩|⟨x,y⟩
  · exact z.draw a m i (D.show_move l f) (D.show_move p x) (D.show_move q y) h
  exact z.flip.draw a m i (D.show_move l f) (D.show_move q x) (D.show_move p y) h

end ForkAt

end Hex.Honey.World
