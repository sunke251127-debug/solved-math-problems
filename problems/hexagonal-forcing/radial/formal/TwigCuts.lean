import TwigTrim

/-! Eliminate the existential list at a group of zero through five ports. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}
variable {r u : Pose} {l : ℕ} {e f : Limb} {L : List Limb}
variable {R S T : Multiset ℕ} {G : List Pose} {V : List ℕ}
variable {j : ℕ}

theorem Trim.cut0 (w : Trim [] j R) :
    Request [] [] R ∧ 1=j := by
  obtain ⟨V,t,s⟩ := w
  have r := t.width
  rcases V with  _|⟨_,_⟩ <;> simp at r
  refine ⟨t,?_⟩
  simp only [List.sum_nil] at s
  omega

theorem Trim.cut1 {p0 : Bay} (w : Trim [p0] j R) :
    ∃ u0, Request [p0] [u0] R ∧ u0+1=j := by
  obtain ⟨V,t,s⟩ := w
  have r := t.width
  rcases V with _|⟨u0, _|⟨_,_⟩⟩ <;> simp at r
  refine ⟨u0,t,?_⟩
  simp only [List.sum_nil,List.sum_cons] at s
  omega

theorem Trim.cut2 {p0 p1 : Bay} (w : Trim [p0,p1] j R) :
    ∃ u0 u1, Request [p0,p1] [u0,u1] R ∧ u0+u1+1=j := by
  obtain ⟨V,t,s⟩ := w
  have r := t.width
  rcases V with _|⟨u0,_|⟨u1, _|⟨_,_⟩⟩⟩ <;> simp at r
  refine ⟨u0,u1,t,?_⟩
  simp only [List.sum_nil,List.sum_cons] at s
  omega

theorem Trim.cut3 {p0 p1 p2 : Bay} (w : Trim [p0,p1,p2] j R) :
    ∃ u0 u1 u2, Request [p0,p1,p2] [u0,u1,u2] R ∧ u0+u1+u2+1=j := by
  obtain ⟨V,t,s⟩ := w
  have r := t.width
  rcases V with _|⟨u0,_|⟨u1,_|⟨u2, _|⟨_,_⟩⟩⟩⟩ <;> simp at r
  refine ⟨u0,u1,u2,t,?_⟩
  simp only [List.sum_nil,List.sum_cons] at s
  omega

theorem Trim.cut4 {p0 p1 p2 p3 : Bay} (w : Trim [p0,p1,p2,p3] j R) :
    ∃ u0 u1 u2 u3, Request [p0,p1,p2,p3] [u0,u1,u2,u3] R ∧ u0+u1+u2+u3+1=j := by
  obtain ⟨V,t,s⟩ := w
  have r := t.width
  rcases V with _|⟨u0,_|⟨u1,_|⟨u2,_|⟨u3, _|⟨_,_⟩⟩⟩⟩⟩ <;> simp at r
  refine ⟨u0,u1,u2,u3,t,?_⟩
  simp only [List.sum_nil,List.sum_cons] at s
  omega

theorem Trim.cut5 {p0 p1 p2 p3 p4 : Bay} (w : Trim [p0,p1,p2,p3,p4] j R) :
    ∃ u0 u1 u2 u3 u4, Request [p0,p1,p2,p3,p4] [u0,u1,u2,u3,u4] R ∧ u0+u1+u2+u3+u4+1=j := by
  obtain ⟨V,t,s⟩ := w
  have r := t.width
  rcases V with _|⟨u0,_|⟨u1,_|⟨u2,_|⟨u3,_|⟨u4, _|⟨_,_⟩⟩⟩⟩⟩⟩ <;> simp at r
  refine ⟨u0,u1,u2,u3,u4,t,?_⟩
  simp only [List.sum_nil,List.sum_cons] at s
  omega

end Radial
end Hex.Honey
