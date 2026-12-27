import OpenLaw
import SumSlice3
import SumSlice4
import SumSlice5
import SumSlice6
import SumSlice35
import StepTile
import JointMinimum

/-! The actual chain with its matching, including all four residues.
The spectrum and the upper bound for J are statements on cell sets. -/
namespace Hex.Honey.Charge
open Cases

def straight (r : ℕ) : ℕ → Patch
  | 0 => match r with
    | 0 => t3.patch
    | 1 => t4.patch
    | 2 => t5.patch
    | _ => t6.patch
  | n+1 => relocate (-(13,-2)) (paste (straight r n) t35.patch)

theorem insert_law : CycleLaw t35.patch (13,-2) :=
  ⟨_,_,_,_,Slice35.insert,fun z i j => Slice35.entries z i j⟩

variable {r : ℕ}

theorem straight_start (hr : r<4) : Ready (straight r 0) (22+9*r) (3+r) 0 ∧
    OpenLaw (straight r 0) r 0 := by
  have a : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  rcases a with rfl|rfl|rfl|rfl
  · exact ⟨start3,_,_,_,_,Slice3.init,fun z o => Slice3.entries z o⟩
  · exact ⟨start4,_,_,_,_,Slice4.init,fun z o => Slice4.entries z o⟩
  · exact ⟨start5,_,_,_,_,Slice5.init,fun z o => Slice5.entries z o⟩
  · exact ⟨start6,_,_,_,_,Slice6.init,fun z o => Slice6.entries z o⟩

theorem straight_law (hr : r<4) (n : ℕ) :
    Ready (straight r n) (22+9*r+35*n) (3+r+4*n) 0 ∧ OpenLaw (straight r n) r n := by
  induction n with
  | zero => exact straight_start hr
  | succ n ih =>
    obtain ⟨a,b⟩ := ih
    rw [straight,show 22+9*r+35*(n+1)=22+9*r+35*n+35 by omega,
       show 3+r+4*(n+1)=3+r+4*n+4 by omega]
    exact ⟨a.step more,b.advance insert_law a.perfect more.perfect
      ⟨a.last,more.first,a.paired,more.input⟩ more.output⟩

theorem straight_count (hr : r<4) (n : ℕ) :
    ∃ A, (straight r n).C=areaOf A ∧ Optimal A (3+r+4*n) ∧ ClosedLaw A r n := by
  obtain ⟨a,b⟩ := straight_law hr n
  obtain ⟨A,_,e,_⟩ := a.disk.flat
  have f : FirstTile (22+9*r+35*n) (3+r+4*n) (straight r n) 0 :=
    ⟨a.disk,a.perfect,a.need,a.last,a.paired⟩
  refine ⟨A,e,f.attains e (by omega) ?_,b.close a.disk a.perfect e⟩
  rw [formula]
  have := ceil_formula (show 3 ≤ 3+r+4*n by omega)
  omega

theorem J_ceiling (hr : r<4) (n : ℕ) : J (3+r+4*n) ≤ Q r n (1:ℕ) := by
  obtain ⟨A,_,a,b⟩ := straight_count hr n
  exact (J_le (by omega) a).trans b.mass.le

end Hex.Honey.Charge
