import SameOrbit

/-! The endpoints after attaching the preserving pair certify unequal widths and exclude a half-turn. -/
namespace Hex.Honey.FourArms
open Finset ThreeArms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k n : ℕ}
variable {v p q : Pt}
open RangeProof
variable {t x y b c d : ℤ}

def Fits (b c d x y t : ℤ) :=
  3≤x ∧ b≤x+13 ∧ d≤y+3 ∧ t-c≤x+y+14 ∧ t+2≤x+2*y ∧ t<2*y+4

theorem combined_range (h : Bounds A 0 b c d (t-d) (t-c)) (m : 1≤n)
    (a : Measure X x y n) (u : Fits b c d x y t) :
    Bounds (doubled t A X) 0 (x+2+11*n) (t-(x+y+1+13*n)) (y+1+2*n)
      (t-(y+1+2*n)) (x+y+1+13*n) := by
  have f := flipped_ranges a t
  unfold Measure at a
  unfold Fits at u
  unfold doubled
  convert h.join (a.join f) using 1 <;> omega

theorem preserving_single (e : reflected t A=A) (h : Bounds A 0 b c d (t-d) (t-c))
    (m : 1≤n) (a : Measure X x y n) (u : Fits b c d x y t) :
    SingleAxis false (doubled t A X) := by
  have v := combined_range h m a u
  unfold Fits at u
  refine ⟨⟨?_,?_⟩,keep_both e X⟩
  · rintro ⟨g,i,r⟩
    have := v.center i r
    omega
  intro j
  have := v.equal_three j
  omega

theorem single_base (e : reflected t A=A)
    (h : Bounds A 0 b c d (t-d) (t-c)) (x : b≠d-c) (y : b+c+d≠(t-d)+(t-c)) :
    SingleAxis false A := by
  refine ⟨⟨?_,?_⟩,keepPose t,rfl,(by change (!tint (4:I))=false;decide),e.symm⟩
  · rintro ⟨g,i,r⟩
    have := h.center i r
    omega
  intro j
  have := h.equal_three j
  omega

end Hex.Honey.FourArms
