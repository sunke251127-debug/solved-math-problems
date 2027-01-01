import CombPair
import GroveFibers

/-! One prescribed size can be omitted along the long arm. At the outermost split we use two rays directly from the root. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
open Radial
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)}
  {h i j x y z u v w k n : ℕ} {D E : World}
variable {R S U V : Multiset ℕ} {K : Rows} {a b c d e m : ℕ}

theorem rung (m : ℕ) : pathSizes (m+1)={m+1}+pathSizes m := rfl

theorem path_last (m : ℕ) (h : 0<m) : pathSizes m={m}+pathSizes (m-1) := by
  cases m with
  | zero => omega
  | succ m => exact rung m

theorem drop_size (a : 1≤i) (b : i<m) :
    ∃ R : Multiset ℕ, Train 1 m R ∧ R+{i}=pathSizes m+{1} := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : i=m
    · subst i
      have q := Train.step (show 1≤1 from le_rfl) (Nat.zero_le 1)
        (Train.straight 2 (m-1))
      rw [show 1+(m-1)+1+0=m+1 by omega] at q
      refine ⟨_,q,?_⟩
      rw [rung m,path_last m a,cons_plus,show pathSizes 1={1} from rfl,
        show pathSizes 0=0 from rfl,add_zero]
      ac_rfl
    obtain ⟨R,r,s⟩ := ih (by omega)
    refine ⟨_,Train.extend (r.later (show 1≤1+1 by decide)),?_⟩
    rw [rung,cons_plus,add_assoc,s,add_assoc]

theorem trail_outline (h m : ℕ) :
    trail h m={0}+outline h (pathSizes m) := by
  induction m with
  | zero => simp [trail,pathSizes,outline]
  | succ m ih =>
    rw [trail,ih,pathSizes,outline_cons,rings,show 35*(m+1)-13=22+35*m by omega]
    ac_rfl

theorem outline_add (h : ℕ) (R S : Multiset ℕ) :
    outline h (R+S)=outline h R+outline h S := by
  simp only [outline,Multiset.map_add,Multiset.sum_add]

def fixedPaths (x y z : ℕ) := pathSizes (x-1)+(pathSizes (y-1)+
    (pathSizes (x+y-1)+pathSizes (z-1)))

theorem two_ends (h x y z : ℕ) :
    choice h x y z 1=sheet h x y z (fixedPaths x y z+(pathSizes (x+z-1-1)+{1})) := by
  have a : Multiset.replicate 36 (0:ℕ)=Multiset.replicate 27 0+
      ({0}+{0}+{0}+{0}+{0}+{0}+{0}+{0}+{0}) := by decide +kernel
  simp only [choice,record,fringe,traceList,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,trail_outline,sheet,fixedPaths,outline_add,show pathSizes 1={1} from rfl,
    show outline h (pathSizes 0)=0 by simp [pathSizes,outline],add_zero,a]
  ac_rfl

end Forests
end Hex.Honey
