import BoughData

/-! Each positive nonroot multiplicity is recovered at its own residue even for truncated complements in other entries. -/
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
theorem rings_pick {j : ℕ} (s : 1≤j) (n i : ℕ) :
    (rings (cells n) i).count (35*j-13)=(if j=i then 1 else 0) := by
  have e : 35*j-13=35*i-13 ↔ j=i := by omega
  have a : 35*j-13≠0 := by omega
  have b : 35*j-13≠35*i := by omega
  have c : 35*j-13≠cells n-(35*i-13) := by unfold cells;omega
  have d : 35*j-13≠cells n-35*i := by unfold cells;omega
  simp [rings,binary,Multiset.count_cons,a,b,c,d,e]

theorem outline_pick (n : ℕ) (T : Multiset ℕ) (s : 1≤j) :
    (outline (cells n) T).count (35*j-13)=T.count j := by
  induction T using Multiset.induction_on with
  | empty => simp [outline]
  | @cons i T ih =>
    rw [outline_cons,Multiset.count_add,rings_pick s,ih,Multiset.count_cons]
    split <;> omega

theorem sheet_pick {R : Multiset ℕ}
    (d : sheet (cells n) x y z R=sheet (cells n) x y z T) (s : 1≤j) :
    R.count j=T.count j := by
  unfold sheet at d
  rw [← outline_pick n R s,← outline_pick n T s,add_left_cancel d]

theorem sheet_inj {R : Multiset ℕ} (v : 0 ∉ R) (w : 0 ∉ T)
    (d : sheet (cells n) x y z R=sheet (cells n) x y z T) : R=T := by
  ext j
  cases j with
  | zero => rw [Multiset.count_eq_zero.mpr v,Multiset.count_eq_zero.mpr w]
  | succ j => exact sheet_pick d (by omega)

end Forests
end Hex.Honey
