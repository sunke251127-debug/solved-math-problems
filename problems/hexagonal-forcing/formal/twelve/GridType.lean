import CentreFrame
import PointOrders

/-! The absolute lattice stabilizer records angles, colour action and existence of a common lattice point. These data determine a conjugate of the entire stabilizer. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

variable {r : ℕ} {s e : Bool} {p q : Pt}

def GridType (A : Finset Pt) (r : ℕ) (b s e : Bool) :=
  Detail A r b s ∧ (HasPoint A ↔ e=false)

def GridOrders (k r : ℕ) (b s e : Bool) :=
  Detailed k r b s ∧ (e=true ↔ r=2 ∧ ¬IsHalfTurn.FaceOrder k)

theorem grid_orders (l : 1≤k) (a : Optimal A k) (u : Detail A r b s) :
    GridType A r b s e ↔ (e=true ↔ r=2 ∧ ¬IsHalfTurn.FaceOrder k) := by
  rw [GridType,point_orders l a u.1,and_iff_right u]
  by_cases t : r=2 <;> cases e <;> simp [t]

theorem grid_spectrum (l : 1≤k) :
    Realized k (fun A => GridType A r b s e) ↔ GridOrders k r b s e := by
  constructor
  · rintro ⟨A,a,p⟩
    exact ⟨(detailed_spectrum l).mp ⟨A,a,p.1⟩,(grid_orders l a p.1).mp p⟩
  rintro ⟨d,h⟩
  obtain ⟨A,a,t⟩ := (detailed_spectrum l).mpr d
  exact ⟨A,a,(grid_orders l a t).mpr h⟩

theorem normal_form (l : 1≤k) (a : Optimal A k) (p : GridType A r b s e) :
    FitsModel A r b s e := by
  cases e
  · exact block_point l a p.1 (p.2.mpr rfl)
  obtain ⟨rfl,z⟩ := ((grid_orders l a p.1).mp p).mp rfl
  obtain ⟨g,t,w⟩ := (is_half_size p.1.1.1).mpr (.inl rfl)
  obtain ⟨v,_,_,i,y⟩ := (t.centre_orders w l a).2.2.mpr z
  exact block_edge t w (card_pos.mpr a.1.1) y.symm p.1.1 s

theorem grid_complete (A : Finset Pt) : ∃ r b s e, GridType A r b s e := by
  refine ⟨(angles A false).card,decide (ParityMotion true A A),decide (AxisSign false A),
    decide (¬HasPoint A),?_⟩
  simp [GridType,Detail,Has]

theorem GridType.unique {n : ℕ} {c t f : Bool} (u : GridType A r b s e)
    (v : GridType A n c t f) : r=n ∧ b=c ∧ s=t ∧ e=f := by
  obtain ⟨rfl,rfl⟩ := unique_type u.1.1 v.1.1
  have y := u.1.2.symm.trans v.1.2
  have z := u.2.symm.trans v.2
  exact ⟨rfl,rfl,by cases s <;> cases t <;> simp_all,by cases e <;> cases f <;> simp_all⟩

end PointGroup

end Hex.Honey
