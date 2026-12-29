import CentralZero
import SixGeometry

/-! All three possible axes are equivalent for an origin-centered rotation. At order three the central patch fills the optimum. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Grow ThreeArms

theorem Congruent.take_mirror (h : Congruent A B) (e : ParityMotion true A A) :
    ParityMotion true B B := by
  obtain ⟨g,m⟩ := Congruent.pose_iff.mp h
  have q : ParityMotion g.mirror A B := ⟨g,rfl,m⟩
  have y := (q.symm.trans e).trans q
  rw [show xor g.mirror (xor true g.mirror)=true by cases g.mirror <;> rfl] at y
  exact y

theorem mirror_at_three (a : Optimal A 3) (t : Threefold A) :
    ParityMotion true A A := by
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  obtain ⟨g,u,e⟩ := t
  let p : D.ThirdTurn := ⟨g,u,by rw [funext g.action];exact e⟩
  obtain ⟨i,b⟩ := p.central_area le_rfl a
  have z := (D.initial_areas le_rfl a.2.2.1 a.2.2.2 (by decide)).2 i
  obtain ⟨c,F,l,_⟩ := p.six_center le_rfl a b z.1
  have h : D.clip i=D.A := by
    apply eq_of_subset_of_card_le
    · intro y w
      rcases mem_union.mp w with s|s
      · exact D.area_sub i s
      obtain ⟨t,_,v⟩ := (D.sector i).in_visible.mp s
      exact D.room_sub _ (mem_filter.mp v).1
    rw [← l,card_image_of_injective _ F.inj,show D.A.card=H 3 from a.2.2.2]
    rw [(main_result.2.2 3 (by decide)).1]
    decide +kernel
  have g : Congruent best3_3.toFinset A := ⟨c,F,h.symm.trans l.symm⟩
  refine g.take_mirror ⟨⟨(10,-5),1,true⟩,rfl,?_⟩
  decide +kernel

theorem mirror_from_turn (hk : 3≤k) (a : Optimal A k) (r : ThreeArms.turn A=A)
    (d : ParityMotion true A A) : ThreeArms.reflect A=A := by
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  have e : D.A=D.A.image rho.chart.f := by rw [funext rho.action];exact r.symm
  let p : D.ThirdTurn := ⟨rho,⟨rfl,.inl rfl⟩,e⟩
  obtain ⟨i,b⟩ := p.central_area hk a
  obtain ⟨h,u,w⟩ := d
  obtain ⟨q,hq,_⟩ := p.reflection hk a b u w
  subst h
  obtain ⟨x,_,v⟩ := p.fixed_cell hk a b
  have z : q.g.map x=x :=
    bary_fixed (A:=D.A) (card_pos.mpr (D.flat.non))
      (p.turn.bary_zero r.symm v) w
  have y : x=0 := p.turn.unique v (by change rho.map 0=0;decide +kernel)
  rw [y] at z
  have h : q.g.center=0 := (q.g.home_point.symm.trans (q.g.action 0)).trans z
  have turns : ∀ j : I, (!tint j)=true → j=1 ∨ j=3 ∨ j=5 := by decide
  have eq (x : Pt) : sigma.map x=q.g.map x ∨ sigma.map x=rho.map (q.g.map x) ∨
      sigma.map x=rho.map (rho.map (q.g.map x)) := by
    rcases turns _ q.colour with j|j|j <;>
      simp [Pose.map,Chart.rot,j,h,u,Prod.ext_iff]
  have keep (x : Pt) (m : x ∈ A) : rho.map x ∈ A := by
    rw [← r]
    exact mem_image_of_mem _ m
  apply eq_of_subset_of_card_le
  · intro v l
    obtain ⟨x,g,rfl⟩ := mem_image.mp l
    have s : q.g.map x ∈ A := by rw [w];exact mem_image_of_mem _ g
    rcases eq x with z|z|z
    · exact z.symm ▸ s
    · exact z.symm ▸ keep _ s
    exact z.symm ▸ keep _ (keep _ s)
  rw [reflect_card]

end Hex.Honey
