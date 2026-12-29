import UnequalArms

/-! Four asymmetric families cover all orders at least seven, with or without any 35-cell extensions. -/
namespace Hex.Honey.FourArms
open Finset ThreeArms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k n : ℕ}
variable {v p q : Pt}
open RangeProof
variable {z i j : ℤ}

theorem Deep.one (m : Deep A X k z) (o : Other Z z i j)
    (r : Apart (A \ half z (socket 3 z)) Z) (s : LeftChoice z i j n) :
    Realized (k+5+4*n) TrivialStabilizer := by
  have q := m.index
  have c := q.cost n
  have u : 0≤z ∧ 2≤k := by unfold Zone at q; omega
  obtain ⟨Y,t,l,p,w⟩ := m.first.grow m.away u.1 m.line n
  have a : ArmPrice true (socket 3 z) Y true (3+4*n) := t
  have v : ArmPrice true (half z (socket 3 z)) Z false 3 := o.free
  have d := w
  unfold Reach at d
  have gap : Apart Y Z := right_separate (fun _ h => (d.limits _ h).1)
    (fun _ h => (o.endpt.limits _ h).2.1)
  have x := (m.pairs.turn.attach a l p).attach v o.size (r.lift_sdiff gap)
  rw [show k-1+(3+4*n)+3=k+5+4*n by omega,
    show H k+(22+35*n)+22=H (k+5+4*n) by omega,union_assoc] at x
  exact ⟨_,x.close (by omega) rfl,uneven m.pairs.core q w o.endpt s⟩

theorem Deep.bare (m : Deep A X k z) (o : Other Z z (-7) (-2))
    (r : Apart (A \ half z (socket 3 z)) Z) (n : ℕ) :
    Realized (k+5+4*n) TrivialStabilizer := by
  by_cases h : n=0 ∨ z=0
  · exact m.one o r (.inl ⟨h,rfl,rfl⟩)
  have q := m.index
  unfold Zone at q
  exact m.one m.first.other (strip (g:=halfPose z) m.pairs.core.sym.2 m.away)
    (.inr ⟨by omega,by omega,rfl,rfl⟩)

end Hex.Honey.FourArms
