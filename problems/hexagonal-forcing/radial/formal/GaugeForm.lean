import GaugeBare

/-! The central correction gives a subtraction-free decomposition valid in every realization. -/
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

def firstPart (h x y z : ℕ) :=
  frame h x y z + limb h x + limb h y + limb h (x+y) + limb h z + limb h (x+z)

theorem limb_true (a : 0<i) (h : ℕ) : limb h i=binary h (unitWidth i) := by
  rw [limb,unitWidth,show 22+35*(i-1)=35*i-13 by omega]

theorem first_part (v : Shores.Five.Valid x y z) (h : ℕ) :
    firstPart h x y z+(extras x y z).map times=
      {times (x+y+z)}+Fours h (roots x y z) := by
  obtain ⟨a,b,d⟩ := v
  rw [firstPart,limb_true a,limb_true b,limb_true (show 0<x+y by omega),
    limb_true (show 0<z by omega),limb_true (show 0<x+z by omega),roots,extras,
    fours_at,fours_at,fours_at,fours_at,fours_at,
    show Fours h 0=0 by simp [Fours]]
  have more (a : ℕ) (M : Multiset ℕ) : insert a M={a}+M := rfl
  simp only [Multiset.map_cons,Multiset.map_zero]
  simp only [frame,face,binary,more,cons_plus,times,add_zero]
  ac_rfl

theorem full_sheet (v : Shores.Five.Valid x y z) (d : R.card+5=n) :
    sheet (cells n) x y z R+(extras x y z).map times=
      complete n x y z (roots x y z+R) := by
  rw [complete_split,fours_sum,show 6*n+6=36+6*R.card by omega,
    Multiset.replicate_add]
  have t : sheet (cells n) x y z R=Multiset.replicate 36 0+
      firstPart (cells n) x y z+outline (cells n) R := by
    simp only [sheet,firstPart,add_assoc]
  rw [t,outline_equal]
  calc
    _ = Multiset.replicate 36 0 + Multiset.replicate (6*R.card) 0 +
          (firstPart (cells n) x y z + (extras x y z).map times) + Fours (cells n) R := by
            ac_rfl
    _ = _ := by rw [first_part v];ac_rfl

theorem Reading.sheet_eq (p : Reading n x y z T U K) :
    T=sheet (cells n) x y z (children K) := by
  suffices h : T+(extras x y z).map times=sheet (cells n) x y z (children K)+
      (extras x y z).map times from add_right_cancel h
  rw [p.table,p.inventory,full_sheet p.valid p.remaining.1]

theorem remainder_form (v : Shores.Five.Valid x y z) (d : n=total x y z)
    (f : AmbiguousRecord (degree n) (Shores.Five.trace (cells n) x y z) T) :
    ∃ R : Multiset ℕ, R.card+5=n ∧ (∀ i ∈ R, 1≤i ∧ i<x+z) ∧
      T=sheet (cells n) x y z R := by
  obtain ⟨_,_,p⟩ := normalized f v d
  exact ⟨_,p.remaining.1,p.remaining.2,p.sheet_eq⟩

end Forests
end Hex.Honey
