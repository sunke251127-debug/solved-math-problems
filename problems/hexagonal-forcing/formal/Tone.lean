import AcrossCorner
import RankMarks

/-! Assign a preferred colour to each residual region. A terminal
is active only if all its incident regions prefer its own colour. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

noncomputable def layerBit (p : D.Area → Bool) (b : D.Block) : Bool :=
  if n : b ∈ D.tops then
    if ∀ i, b ∈ D.sites i → p i=D.hue b then D.hue b else !D.hue b
  else p (D.middle_cover n).choose

variable {p : D.Area → Bool}
theorem layer_mid (p : D.Area → Bool) (m : b ∈ D.middles i) : D.layerBit p b=p i := by
  have n := (D.atMiddle.mp m).2
  have u := D.middle_unique m _ (D.atMiddle.mp (D.middle_cover n).choose_spec).1
  rw [layerBit,dif_neg n,u]

theorem layer_top (a : D.Separated) (p : D.Area → Bool) (m : b ∈ D.starts c) :
    D.layerBit p b=c ↔ ∀ i, b ∈ D.sites i → p i=c := by
  have h := D.in_gate m
  rw [layerBit,dif_pos (D.inTops.mpr h),(D.side_eq a h).mp m]
  split
  next e => exact iff_of_true rfl e
  next e => exact iff_of_false (by cases c <;> decide) e

theorem layer_first (a : D.Separated) (m : b ∈ D.sites i) (n : b ∉ D.starts (!c))
    (v : D.layerBit p b=c) : p i=c := by
  rcases D.site_split c m with h|h|h
  · exact (D.layer_mid p h).symm.trans v
  · exact (D.layer_top a p (D.atPort.mp h).2).mp v i m
  · exact (n (D.atPort.mp h).2).elim

theorem layer_valid (a : D.Separated) (p : D.Area → Bool) : OrderStates D.le (D.layerBit p) := by
  intro b x t w
  refine D.by_steps (fun y => D.layerBit p y=true) ?_ t w
  intro e m u
  change D.layerBit p (D.origin true e)=true at u
  change D.layerBit p (D.origin (!true) e)=true
  by_cases v : D.origin true e=D.origin (!true) e
  · rwa [← v]
  obtain ⟨i,s,r⟩ := D.cross_zone true m v
  have o := D.direct true m
  have z : D.origin true e ∉ D.starts (!true) := fun h =>
    v (mem_minima.mp h _ (D.via_view.mpr o)).symm
  have y : D.origin (!true) e ∉ D.starts true := fun h => v (mem_minima.mp h _ o)
  have l := D.layer_first a s z u
  cases eq : D.layerBit p (D.origin (!true) e)
  · have d := D.layer_first a (c:=false) r y eq
    rw [l] at d
    contradiction
  · rfl

theorem different_tag {v w : V} {u : Pt} (m : u ∈ i.val) (l : v ∈ corners u)
    (r : w ∈ corners u) (y : (D.figures i).y=0) (s : D.lab v ∈ D.tops)
    (t : D.lab w ∈ D.tops) : D.lab v=D.lab w := by
  obtain ⟨j,rfl⟩ := mem_corners.mp l
  obtain ⟨k,rfl⟩ := mem_corners.mp r
  have e := (D.sector i).none_double y m
  exact congrArg Subtype.val (card_le_one.mp e _
    (D.tag_of_corner m j ⟨_,s⟩ rfl) _ (D.tag_of_corner m k ⟨_,t⟩ rfl))

theorem enters_mid (m : b ∈ D.ports (!c) i) (y : (D.figures i).y=0) :
    ∃ x ∈ D.middles i, x ≠ b ∧ D.view c x b := by
  obtain ⟨h,w⟩ := D.atPort.mp m
  obtain ⟨e,n,g⟩ := D.side_change (D.in_gate w) h
  have le := D.direct c (edges_mono (D.area_sub i) n)
  have k : ¬(D.origin c e=b ↔ D.origin (!c) e=b) := by
    cases c
    · exact fun x => g x.symm
    · exact g
  have l : D.origin c e ≠ b := by
    intro u
    rw [u] at le
    have t := mem_minima.mp w _ (D.via_view.mpr le)
    exact k ⟨fun _ => t,fun _ => u⟩
  have r : D.origin (!c) e=b := by
    by_contra x
    exact k (iff_of_false l x)
  rw [r] at le
  refine ⟨D.origin c e,D.atMiddle.mpr ⟨D.atVertex ((v_iff ..).mpr ⟨e,n,end_hit ..⟩),?_⟩,l,le⟩
  intro t
  obtain ⟨q,v,z⟩ := mem_edges.mp n
  have a : D.origin (!c) e ∈ D.tops := r.symm ▸ D.inTops.mpr (D.in_gate w)
  exact l ((D.different_tag v (hit_cell z (end_hit c e)) (hit_cell z (end_hit (!c) e)) y t a).trans r)

theorem layer_inactive (a : D.Separated) (m : b ∈ D.starts c)
    (u : b ∈ pins D.le (D.layerBit p)) (e : D.layerBit p b ≠ c) :
    ∃ i, b ∈ D.sites i ∧ (D.figures i).y ≠ 0 := by
  obtain ⟨i,h,n⟩ := not_forall.mp (mt (D.layer_top a p m).mpr e) |>.imp
    (fun _ g => Classical.not_imp.mp g)
  have j : ∀ v w : Bool, v ≠ w → v=(!w) := by decide
  have r := j _ _ e
  have t := j _ _ n
  refine ⟨i,h,fun y => ?_⟩
  obtain ⟨x,q,z,v⟩ := D.enters_mid (c:=!c) (D.atPort.mpr ⟨h,by simpa using m⟩) y
  exact z ((D.pin_as r).mp u x ((D.layer_mid p q).trans t) v)

end Hex.Honey.World
