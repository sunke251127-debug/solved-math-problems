import GridType

/-! Two stabilizers are conjugate inside the lattice isometry group precisely when all four entries of their type coincide. Separate frames on the two shapes avoid choosing a preferred origin. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

variable {r : ℕ} {s e : Bool} {p q : Pt}

def SameMoves (A B : Finset Pt) := ∀ g : Pose, A=A.image g.map ↔ B=B.image g.map

def Conjugate (A B : Finset Pt) :=
  ∃ X Y, Congruent A X ∧ Congruent B Y ∧ SameMoves X Y

theorem GridType.move (p : GridType A r b s e) (h : Congruent A B) :
    GridType B r b s e := by
  refine ⟨⟨transfer h p.1.1,?_⟩,?_⟩
  · exact Iff.trans ⟨h.symm.take_axis,h.take_axis⟩ p.1.2
  exact Iff.trans ⟨fun u => u.move h.symm,fun u => u.move h⟩ p.2

theorem GridType.same (p : GridType A r b s e) (v : SameMoves A B) :
    GridType B r b s e := by
  unfold SameMoves at v
  have f : angles B false=angles A false := by
    ext i
    simp only [angle_iff,← v]
  have m : ParityMotion true B B ↔ ParityMotion true A A := by
    simp only [ParityMotion,← v]
  have n : AxisSign false B ↔ AxisSign false A := by
    simp only [AxisSign,← v]
  have t : HasPoint B ↔ HasPoint A := by
    simp only [HasPoint,Common,← v]
  exact ⟨⟨⟨(congrArg Finset.card f).trans p.1.1.1,m.trans p.1.1.2⟩,n.trans p.1.2⟩,t.trans p.2⟩

theorem Conjugate.take (h : Conjugate A B) (p : GridType A r b s e) :
    GridType B r b s e := by
  obtain ⟨_,_,u,v,w⟩ := h
  exact ((p.move u).same w).move v.symm

theorem conjugate_iff {j n : ℕ} {c t f : Bool}
    (z : 1≤k) (w : 1≤j) (a : Optimal A k) (d : Optimal B j)
    (p : GridType A r b s e) (q : GridType B n c t f) :
    Conjugate A B ↔ r=n ∧ b=c ∧ s=t ∧ e=f := by
  constructor
  · intro h
    exact (h.take p).unique q
  rintro ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨X,m,y⟩ := normal_form z a p
  obtain ⟨Y,l,o⟩ := normal_form w d q
  exact ⟨X,Y,m,l,fun g => (y g).trans (o g).symm⟩

end PointGroup

end Hex.Honey
