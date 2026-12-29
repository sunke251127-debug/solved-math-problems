import SignCarrier

/-! Read the translation of each of the three possible colour-preserving reflections from coordinate extrema. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace RangeProof
variable {a b c d e f r s t u v w : ℤ} {p q : Pt → ℤ}
theorem Ends.add_min (m : Ends A p a b) (n : Ends A q c d) (w : A=A.image g.map)
    (y : ∀ x, q (g.map x)=t+p x) : c=t+a := by
  have z := m.add y
  rw [← w] at z
  exact (n.unique z).1

theorem Ends.sub_min (m : Ends A p a b) (n : Ends A q c d) (w : A=A.image g.map)
    (y : ∀ x, q (g.map x)=t-p x) : c=t-b := by
  have z := m.sub y
  rw [← w] at z
  exact (n.unique z).1

theorem same_pose {x : Pt} {i : I} (h : g.mirror=true) (v : g.turn=i)
    (u : g.center.1=x.1) (w : g.center.2=x.2) : g=⟨x,i,true⟩ := by
  cases g
  simp only [Pose.mk.injEq]
  exact ⟨Prod.ext u w,v,h⟩

theorem Bounds.no_even (m : Bounds A a b c d e f)
    (n₀ : A≠A.image (Pose.mk (a-c,c-a) 0 true).map)
    (n₂ : A≠A.image (Pose.mk (a+f,0) 2 true).map)
    (n₄ : A≠A.image (Pose.mk (0,c+f) 4 true).map) :
    ¬AxisSign false A := by
  rintro ⟨g,y,h,w⟩
  have z : ∀ t : I, (!tint t)=false → t=0 ∨ t=2 ∨ t=4 := by decide
  rcases z g.turn h with j|j|j
  · have u := m.2.1.add_min (t:=g.center.1) m.1 w (by intro x; simp [Pose.map,y,j,Chart.rot])
    have v := m.1.add_min (t:=g.center.2) m.2.1 w (by intro x; simp [Pose.map,y,j,Chart.rot])
    apply n₀
    rw [← same_pose (x:=(a-c,c-a)) y j (by omega) (by omega)]
    exact w
  · have u := m.2.2.sub_min (t:=g.center.1) m.1 w
      (by intro x; simp [Pose.map,y,j,Chart.rot,SumXY];omega)
    have v := m.2.1.add_min (t:=g.center.2) m.2.1 w (by intro x; simp [Pose.map,y,j,Chart.rot])
    apply n₂
    rw [← same_pose (x:=(a+f,0)) y j (by omega) (by omega)]
    exact w
  have u := m.1.add_min (t:=g.center.1) m.1 w (by intro x; simp [Pose.map,y,j,Chart.rot])
  have v := m.2.2.sub_min (t:=g.center.2) m.2.1 w
    (by intro x; simp [Pose.map,y,j,Chart.rot,SumXY];omega)
  apply n₄
  rw [← same_pose (x:=(0,c+f)) y j (by omega) (by omega)]
  exact w

end RangeProof

end Hex.Honey
