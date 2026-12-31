import GableMap

/-! Place the two branches in the frame supplied by the finite certificate. Optimality makes the recovered subdrawing the entire drawing. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ} {Z P Q W : Stock}

open Gable

theorem contact_origin {F : Chart (D.hue t.val)} (h : (D.sector r).Compact)
    (b : D.Dock r t F) : D.Display r t F Gable.origin := by
  apply D.show_at_triple h b
  funext p
  change F.f p=F.f ((0:Pt)+p)
  rw [zero_add]

theorem display_center {c : Bool} {F : Chart c}
    (h : (D.sector r).Compact) (l : t ∈ D.split.neighbors r)
    (a : D.Display r t F Gable.origin)
    (m : D.Drawn t r (D.branchBody r t) P) :
    ∃ U ∈ P, D.branchBody r t=U.toFinset.image F.f ∧
      (D.sector r).sight t=basePair.toFinset.image F.f := by
  obtain ⟨G,g,e⟩ := D.show_dock h l a
  have y : G.f=F.f := by
    rw [e]
    funext p
    change F.f ((0:Pt)+p)=F.f p
    rw [zero_add]
  obtain ⟨U,u,v⟩ := m G g
  rw [y] at v
  exact ⟨U,u,v,by rw [D.front_pair h g,y]⟩

theorem align_room {c : Bool} {F : Chart c} {B E : List Pt} {g : Pose}
    (e : D.room t.val=E.toFinset.image F.f) (d : aligned B E g=true) :
    D.room t.val=B.toFinset.image (F.comp g.chart).f := by
  change D.room t.val=B.toFinset.image (F.f ∘ g.chart.f)
  have v := same_iff.mp d
  rw [map_list] at v
  rw [e,← image_image,funext g.action,v]

theorem see_arms {c : Bool} {F : Chart c} {R : Triple} (a : Optimal D.A 10)
    (x : D.NineArm t i) (y : D.Blade t j W)
    (l : t ∈ D.split.neighbors r) (e : i≠r) (d : j≠r) (n : i≠j)
    (b : D.Drawn t r (D.branchBody r t) P) (z : Approved Z)
    (v : Arrangement Z W P R) (o : D.room t.val=R.room.toFinset.image F.f)
    (f : D.Display r t F Gable.origin) (g : D.Display i t F R.west)
    (h : D.Display j t F R.east) : Within Z D.A := by
  have u := D.optimal_compact (by decide) a r
  obtain ⟨U,mem,c₀,s₀⟩ := D.display_center u l f b
  have back : Apart U.toFinset (R.room.toFinset \ basePair.toFinset) := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,← o,← s₀,← c₀]
    exact D.body_back
  have apart : Disjoint U.toFinset R.room.toFinset := by
    apply disjoint_left.mpr
    intro p m a
    have q : F.f p ∈ D.branchBody r t := c₀.symm ▸ mem_image_of_mem F.f m
    exact D.body_off q (o.symm ▸ mem_image_of_mem F.f a)
  obtain ⟨B,s,t',H,p,q,w,route⟩ := v _ mem apart back
  have core : D.crownAt r t=B.toFinset.image (F.comp H.chart).f := by
    change D.crownAt r t=B.toFinset.image (F.f ∘ H.chart.f)
    rw [← image_image,funext H.action,← map_list,same_iff.mp p,List.toFinset_append,
      image_union,← c₀,← o,crownAt]
  obtain ⟨X,m,dx,bx⟩ := (x.blade a).placed a e l core (D.show_move g q)
  obtain ⟨Y,j,dy,by'⟩ := y.placed a d l core (D.show_move h w)
  change x.body=_ at dx
  have sep := y.across x n
  rw [dx,dy] at sep
  obtain ⟨J,on,eq⟩ := route _ m bx _ j by' (Apart.back (F.comp H.chart) sep)
  have sub : D.crownAt r t ⊆ D.A :=
    union_subset (sdiff_subset.trans (D.clip_card u).1) (D.room_sub _)
  refine saturated z a ⟨J,on,eq.trans ⟨_,F.comp H.chart,?_⟩⟩
    (union_subset (union_subset sub (x.short (by decide) a).1) y.within)
  rw [core,dx,dy,image_union,image_union]

end World
end Hex.Honey
