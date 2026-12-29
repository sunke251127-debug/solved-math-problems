import WidthLaw
import SixthExclude

/-! Tests that distinguish the three remaining symmetry groups. A group with neither half- nor third-turns has trivial rotation subgroup on an optimum. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

def Unturned (A : Finset Pt) : Prop := ¬Twofold A ∧ ¬Threefold A
def TrivialStabilizer (A : Finset Pt) : Prop := Unturned A ∧ ¬ParityMotion true A A
def OnlyHalf (A : Finset Pt) : Prop := Twofold A ∧ ¬ParityMotion true A A
def OnlyMirror (A : Finset Pt) : Prop := Unturned A ∧ ParityMotion true A A
def Realized (k : ℕ) (P : Finset Pt → Prop) : Prop := ∃ A, Optimal A k ∧ P A

theorem Unturned.trivial (s : Unturned A) (hk : 3≤k) (a : Optimal A k)
    (u : g.mirror=false) (e : A=A.image g.map) : g.turn=0 := by
  rcases optimal_rotation hk a u e with r|r|r
  · exact r
  · exact (s.1 ⟨g,⟨u,r⟩,e⟩).elim
  exact (s.2 ⟨g,r.1,e⟩).elim

namespace RangeProof
variable {a b c d e f : ℤ}

def Distinct (w v u : ℤ) : Prop := w≠v ∧ v≠u ∧ w≠u

theorem Bounds.off_axis (m : Bounds A a b c d e f) (z : Distinct (b-a) (d-c) (f-e)) :
    ¬ParityMotion true A A := by
  intro h
  rcases m.equal_pair h with h|h|h
  · exact z.1 h
  · exact z.2.1 h
  exact z.2.2 h

theorem Bounds.bare (m : Bounds A a b c d e f) (z : Distinct (b-a) (d-c) (f-e))
    (h : ¬Twofold A) : TrivialStabilizer A :=
  ⟨⟨h,fun w => z.1 (m.equal_three w).1⟩,m.off_axis z⟩

theorem Bounds.skew (m : Bounds A a b c d e f) (z : Distinct (b-a) (d-c) (f-e))
    (j : a+b+c+d≠e+f) : TrivialStabilizer A := by
  apply m.bare z
  rintro ⟨g,i,E⟩
  have := m.center i E
  omega

theorem Bounds.gap (m : Bounds A a b c d e f) {p : Pt} (i : p ∈ A)
    (w : (a+b-p.1,c+d-p.2) ∉ A) : ¬Twofold A := by
  rintro ⟨g,r,E⟩
  have h : g.map p ∈ A := by rw [E];exact mem_image_of_mem _ i
  obtain ⟨u,v,_⟩ := m.center r E
  rw [r.point] at h
  rw [u,v] at w
  exact w h

theorem Bounds.single (m : Bounds A a b c d e f)
    (v : b-a≠d-c ∨ d-c≠f-e) (n : ¬Twofold A)
    (e : ParityMotion true A A) : OnlyMirror A := by
  refine ⟨⟨n,?_⟩,e⟩
  intro u
  exact v.elim (fun z => z (m.equal_three u).1) (fun z => z (m.equal_three u).2)

end RangeProof

end Hex.Honey
