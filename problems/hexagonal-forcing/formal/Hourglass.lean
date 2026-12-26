import Pivot
namespace Hex.Honey.World.Arm
open Finset
open scoped Classical
variable {D : World} {w : D.Area} {p q : Pt} {g : I} {y : D.Block}
variable (L : D.Arm w p g)
include L

theorem in_wings (a : q=leafL p g ∨ q=leafR p g) (j : I)
    (n : D.lab (corner q j) ∉ D.tops) :
    ∃ k, D.lab (corner q j)=D.lab (corner p k) := by
  rcases a with rfl|rfl
  · have t : D.lab (corner (leafL p g) j) ≠ L.a.val := fun e => n (e.symm ▸ L.a.property)
    obtain ⟨x,b,c,_⟩ := L.left_mark
    rcases index_six g j with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (t x).elim
    · exact (t b).elim
    · exact ⟨_,L.together⟩
    · exact ⟨_,congrArg _ (back_l p _)⟩
    · exact ⟨_,congrArg _ (wing_l p _)⟩
    · exact (t c).elim
  · have t : D.lab (corner (leafR p g) j) ≠ L.b.val := fun e => n (e.symm ▸ L.b.property)
    obtain ⟨x,b,c,_⟩ := L.right_mark
    rcases index_six g j with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,(congrArg D.lab (extra_r ..)).trans L.together⟩
    · exact (t x).elim
    · exact (t b).elim
    · exact (t c).elim
    · exact ⟨_,congrArg _ (wing_r p _)⟩
    · exact ⟨_,congrArg _ (back_r p _)⟩

theorem central (m : y ∈ D.middles w) :
    ∃ k, y=D.lab (corner p k) := by
  obtain ⟨h,n⟩ := D.atMiddle.mp m
  obtain ⟨v,a,rfl⟩ := D.atSite.mp h
  obtain ⟨u,b,d⟩ := mem_verts.mp a
  obtain ⟨i,rfl⟩ := mem_corners.mp d
  obtain ⟨R⟩ := L.opposite
  rcases L.f.places b with rfl|l|r|l|r
  · exact ⟨_,rfl⟩
  · exact L.in_wings (.inl l) _ n
  · exact L.in_wings (.inr r) _ n
  · exact R.in_wings (.inl (by rw [leafL,step34]; exact l)) _ n
  · exact R.in_wings (.inr (by rw [leafR,step35]; exact r)) _ n

theorem goes (j : I) :
    D.view (low g) (D.lab (anchor p g)) (D.lab (corner p j)) := by
  obtain ⟨R⟩ := L.opposite
  have a := L.left_arc
  have b := L.right_arc
  have d := b
  rw [L.across] at d
  have e := R.left_arc
  rw [low_opp,D.via_view] at e
  have t := R.across
  rw [opp_opp,step35] at t
  rcases index_six g j with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact (D.law_view _).refl _
  · exact b
  · exact d
  · rw [← step34]
    exact (D.law_view _).trans _ _ _ d e
  · rwa [t]

theorem above (m : y ∈ D.middles w) : D.view (low g) (D.lab (anchor p g)) y := by
  obtain ⟨k,rfl⟩ := L.central m
  exact L.goes k

theorem below (m : y ∈ D.middles w) : D.view (low g) y (D.lab (anchor p (g+3))) := by
  obtain ⟨R⟩ := L.opposite
  have a := R.above m
  rwa [low_opp,D.via_view] at a

theorem to_sink (s : D.Separated) (m : y ∈ D.ports (!low g) w) :
    D.view (low g) (D.lab (anchor p (g+3))) y := by
  obtain ⟨R⟩ := L.opposite
  have a := R.to_pivot s (by rwa [low_opp] : y ∈ D.ports (low (g+3)) w)
  rwa [low_opp,D.via_view] at a

theorem top_mid : D.lab (anchor p (g+3)) ∈ D.middles w := L.center_mid _

theorem throughout (s : D.Separated)
    (m : y ∈ D.middles w ∨ y ∈ D.ports (!low g) w) :
    ∀ a ∈ D.ports (low g) w, D.view (low g) a y := by
  intro a h
  apply (D.law_view _).trans _ _ _ (L.to_pivot s h)
  rcases m with k|k
  · exact L.above k
  · exact (D.law_view _).trans _ _ _ (L.above L.top_mid) (L.to_sink s k)
end Hex.Honey.World.Arm
