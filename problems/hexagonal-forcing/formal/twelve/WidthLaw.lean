import Endpoints

/-! Half-turns determine the centre from the supports. A reflection equates two widths, and order three equates all three. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace RangeProof
variable {a b c d e f r s t u v w : ℤ} {p q : Pt → ℤ}
theorem Ends.parallel (m : Ends A p a b) (n : Ends A q c d)
    (E : A=A.image g.map) (h : ∀ x, q (g.map x)=t+p x) : b-a=d-c := by
  have z := m.add h
  rw [← E] at z
  have := n.unique z
  omega

theorem Ends.opposed (m : Ends A p a b) (n : Ends A q c d)
    (E : A=A.image g.map) (h : ∀ x, q (g.map x)=t-p x) : b-a=d-c := by
  have z := m.sub h
  rw [← E] at z
  have := n.unique z
  omega

theorem Ends.paired (m : Ends A p a b) (E : A=A.image g.map)
    (h : ∀ x, p (g.map x)=t-p x) : a+b=t := by
  have z := m.sub h
  rw [← E] at z
  have := m.unique z
  omega

theorem Bounds.center (m : Bounds A a b c d e f) (i : IsHalfTurn g) (E : A=A.image g.map) :
    a+b=g.center.1 ∧ c+d=g.center.2 ∧ e+f=g.center.1+g.center.2 := by
  refine ⟨m.1.paired E ?_,m.2.1.paired E ?_,m.2.2.paired E ?_⟩
  all_goals intro x; simp [i.point,SumXY] <;> omega

theorem Bounds.equal_pair (m : Bounds A a b c d e f) (h : ParityMotion true A A) :
    b-a=d-c ∨ d-c=f-e ∨ b-a=f-e := by
  obtain ⟨g,v,E⟩ := h
  have z : ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
  rcases z g.turn with l|l|l|l|l|l
  · exact .inl (m.1.parallel (t:=g.center.2) m.2.1 E (by intro x; simp [Pose.map,v,l,Chart.rot]))
  · refine .inr (.inl (m.2.1.parallel (t:=g.center.1+g.center.2) m.2.2 E ?_))
    intro x
    simp [Pose.map,v,l,Chart.rot,SumXY]; omega
  · refine .inr (.inr (m.1.opposed (t:=g.center.1+g.center.2) m.2.2 E ?_))
    intro x
    simp [Pose.map,v,l,Chart.rot,SumXY]; omega
  · refine .inl (m.1.opposed (t:=g.center.2) m.2.1 E ?_)
    intro x
    simp [Pose.map,v,l,Chart.rot]; omega
  · refine .inr (.inl (m.2.1.opposed (t:=g.center.1+g.center.2) m.2.2 E ?_))
    intro x
    simp [Pose.map,v,l,Chart.rot,SumXY]; omega
  refine .inr (.inr (m.1.parallel (t:=g.center.1+g.center.2) m.2.2 E ?_))
  intro x
  simp [Pose.map,v,l,Chart.rot,SumXY]; omega

theorem Bounds.equal_three (m : Bounds A a b c d e f) (h : Threefold A) :
    b-a=d-c ∧ d-c=f-e := by
  obtain ⟨g,⟨v,l|l⟩,E⟩ := h
  · have h₁ := m.1.parallel (t:=g.center.2) m.2.1 E (by intro x; simp [Pose.map,v,l,Chart.rot])
    have h₂ := m.2.1.opposed (t:=g.center.1+g.center.2) m.2.2 E
      (by intro x; simp [Pose.map,v,l,Chart.rot,SumXY]; omega)
    exact ⟨h₁,h₂⟩
  have h₁ := m.2.1.parallel (t:=g.center.1) m.1 E
    (by intro x; simp [Pose.map,v,l,Chart.rot])
  have h₂ := m.2.2.opposed (t:=g.center.2) m.2.1 E
    (by intro x; simp [Pose.map,v,l,Chart.rot,SumXY]; omega)
  exact ⟨h₁.symm,h₂.symm⟩

end RangeProof

end Hex.Honey
