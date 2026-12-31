import AngularList

/-! The sixth moment alone is not sufficient for the full eleven catalogue.
Add the squared norm of twice the complex third moment. -/
namespace Hex.Honey
open Finset
variable {A D : Finset Pt}

namespace Angular

def phase (p : Pt) : Pt :=
  let q := cube p
  (2*q.1+q.2,q.2)

theorem phase_turn (i : I) : ∃ h : Pt →+ Pt, (∀ p, norm (h p)=norm p) ∧
    ∀ p, phase (Chart.rot i p)=h (phase p) := by
  have a : ∀ p, norm (-(AddMonoidHom.id Pt) p)=norm p := by simp [norm]
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 from
    (by decide +kernel : ∀ j : I, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) i) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨AddMonoidHom.id Pt,fun _ => rfl,fun _ => rfl⟩
  · refine ⟨-(AddMonoidHom.id Pt),a,fun p => ?_⟩
    change phase (-p.2,p.1+p.2)= -phase p
    ext <;> simp [phase,cube] <;> ring
  · refine ⟨AddMonoidHom.id Pt,fun _ => rfl,fun p => ?_⟩
    change phase (-p.1-p.2,p.1)=phase p
    ext <;> simp [phase,cube] <;> ring
  · refine ⟨-(AddMonoidHom.id Pt),a,fun p => ?_⟩
    change phase (-p.1,-p.2)= -phase p
    ext <;> simp [phase,cube] <;> ring
  · refine ⟨AddMonoidHom.id Pt,fun _ => rfl,fun p => ?_⟩
    change phase (p.2,-p.1-p.2)=phase p
    ext <;> simp [phase,cube] <;> ring
  refine ⟨-(AddMonoidHom.id Pt),a,fun p => ?_⟩
  change phase (p.1+p.2,-p.1)= -phase p
  ext <;> simp [phase,cube] <;> ring

theorem phase_mirror (b : Bool) : ∃ h : Pt →+ Pt, (∀ p, norm (h p)=norm p) ∧
    ∀ p : Pt, phase (if b then (p.2,p.1) else p)=h (phase p) := by
  cases b
  · exact ⟨AddMonoidHom.id Pt,fun _ => rfl,fun _ => rfl⟩
  refine ⟨-flipAxis true,fun p => ?_,fun p => ?_⟩
  · simp [flipAxis,norm]
  ext <;> simp [phase,cube,flipAxis] <;> ring

theorem phase_shift (g : Pose) : ∃ h : Pt →+ Pt, (∀ p, norm (h p)=norm p) ∧
    ∀ p, phase (g.linearPart p)=h (phase p) := by
  obtain ⟨h,r,t⟩ := phase_turn g.turn
  obtain ⟨f,u,v⟩ := phase_mirror g.mirror
  refine ⟨h.comp f,fun p => (r (f p)).trans (u p),fun p => ?_⟩
  have m : g.linearPart p=Chart.rot g.turn (if g.mirror then (p.2,p.1) else p) := by
    change g.map p-g.map 0=_
    simp only [Pose.map,add_sub_add_left_eq_sub]
    have a : (if g.mirror then ((0:Pt).2,(0:Pt).1) else (0:Pt))=0 := by cases g.mirror <;> rfl
    rw [a,show Chart.rot g.turn 0=0 from (by decide +kernel : ∀ i : I, Chart.rot i 0=0) _,sub_zero]
  rw [m,t,v]
  rfl

def combined (A : Finset Pt) := key A+norm (∑ p ∈ A, phase (baryVector A p))

end Angular

theorem Congruent.combined (a : Congruent A D) : Angular.combined A=Angular.combined D := by
  unfold Angular.combined
  rw [a.angular]
  obtain ⟨g,rfl⟩ := pose_iff.mp a
  obtain ⟨h,r,t⟩ := Angular.phase_shift g
  rw [sum_image g.injective.injOn]
  simp only [Pose.bary,t,← map_sum,r]

namespace Grow
open Angular

def bothKeys (B : List Pt) :=
  let t : ℤ := B.length
  let c := B.sum
  localKey B+norm (B.map fun p => phase (t*p.1-c.1,t*p.2-c.2)).sum

theorem combined_exact {B : List Pt} (h : B.Nodup) : bothKeys B=combined B.toFinset := by
  have g : ∑ q ∈ B.toFinset, q=B.sum := by
    rw [List.sum_toFinset _ h]
    simp
  have s (p : Pt) : baryVector B.toFinset p =
      ((B.length:ℤ)*p.1-B.sum.1,(B.length:ℤ)*p.2-B.sum.2) := by
    rw [baryVector,List.toFinset_card_of_nodup h,g]
    ext <;> simp
  unfold combined
  rw [List.sum_toFinset _ h]
  simp only [bothKeys,local_exact h,s]

end Grow
end Hex.Honey
