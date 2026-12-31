import NonaCrown
import TrineCore
import NonaBlock
import PanelFit

/-! Every minimum nine with one three-way contact is represented by
the central list and two copies of the universal 33-cell menu. -/
namespace Hex.Honey
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

def NineLayout (Z : Stock) (R : Triple) :=
  ∃ (B : List Pt) (s t : Seat) (g : Pose), aligned B R.crown g=true ∧
    markFit s R.west g=true ∧ markFit t R.east g=true ∧ JoinsAt Z B s t branchW branchW

namespace World.NineStar
variable {D : World} {r i j : D.Area} {t : D.Gate}
    (h : D.NineStar r t)
include h

theorem all_cells (x : D.NineArm t i) (y : D.NineArm t j)
    (a : i≠r) (b : j≠r) (n : i≠j) :
    D.A=D.crownAt r t ∪ x.body ∪ y.body := by
  obtain ⟨u,w⟩ := h.small_crown.crown_size
  obtain ⟨v,s⟩ := x.short (by decide) h.best
  obtain ⟨z,d⟩ := y.short (by decide) h.best
  symm
  apply eq_of_subset_of_card_le (union_subset (union_subset u v) z)
  have l := (D.at_joint.mp h.linked).1
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨y.clear b l,(x.separate y n).disj⟩),
    card_union_of_disjoint (x.clear a l),w,s,d,h.best.2.2.2,formula]
  decide

theorem covered {Z : Stock} (p : ∀ R ∈ tripods, NineLayout Z R) :
    Within Z D.A := by
  have a := h.best
  have w := D.trim_optimal (by decide) a t
  obtain ⟨F,l⟩ := D.dock_exists (w.small r) (D.at_joint.mp h.linked).1
  obtain ⟨i,j,b,c,d,m,n,u,v⟩ := D.elbow_pair (by decide) a h.pos h.mem
  obtain ⟨R,g,f,⟨G,y,e⟩,K,z,jx⟩ :=
    D.tripod_layout trine_tables.rooms w h.arity l b c d m n u v
  obtain ⟨B,j₁,j₂,P,key,d₁,d₂,z'⟩ := p R g
  have core : D.crownAt r t=B.toFinset.image (F.comp P.chart).f := by
    have eg := same_iff.mp key
    rw [map_list] at eg
    change D.crownAt r t=B.toFinset.image (F.f ∘ P.chart.f)
    rw [h.small_crown.gets_crown l f,← image_image,funext P.action,eg]
  obtain ⟨U,y₁,e₁⟩ := D.show_dock (w.small i) m
    (D.show_move (D.show_at_triple (w.small i) y e) d₁)
  obtain ⟨V,y₂,e₂⟩ := D.show_dock (w.small j) n
    (D.show_move (D.show_at_triple (w.small j) z jx) d₂)
  obtain ⟨x⟩ := h.find_arm m b
  obtain ⟨s⟩ := h.find_arm n c
  obtain ⟨X,xx,dx,bx⟩ := x.placed (by decide) a b l.link core y₁ e₁
  obtain ⟨Y,yy,dy,by'⟩ := s.placed (by decide) a c l.link core y₂ e₂
  have apart := x.separate s d
  rw [dx,dy] at apart
  obtain ⟨L,mem,g⟩ := z' X xx bx Y yy by' (Apart.back (F.comp P.chart) apart)
  exact ⟨L,mem,g.trans ⟨_,F.comp P.chart,by
    rw [h.all_cells x s b c d,core,dx,dy,image_union,image_union]⟩⟩

end World.NineStar

theorem cover_ternary_nine {Z : Stock} (p : ∀ R ∈ tripods, NineLayout Z R)
    {A : Finset Pt} (a : Optimal A 9) (x : HasTriple A) : Within Z A := by
  obtain ⟨D,rfl,t,m⟩ := x
  obtain ⟨_,h⟩ := D.nine_star trine_tables a m
  exact h.covered p

end Hex.Honey
