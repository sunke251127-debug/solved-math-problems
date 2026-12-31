import SameExtent

/-! A measured 35-cell arm and its colour-preserving image give a complete progression with a single such axis. -/
namespace Hex.Honey.FourArms
open Finset ThreeArms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k n : ℕ}
variable {v p q : Pt}
open RangeProof
variable {t x y b c d : ℤ}

structure UpperPair (A : Finset Pt) (k : ℕ) (x y t : ℤ) : Prop where
  sign : reflected t A=A
  pay : MultiCredit A [(socket x y,true),(reflected t (socket x y),true)] k (H k)
  high : ∀ p ∈ A \ socket x y, p.1+p.2≤x+y
  size : ∃ b c d, Bounds A 0 b c d (t-d) (t-c) ∧ Fits b c d x y t

theorem UpperPair.series (a : UpperPair A k x y t) (h : 3≤k) (m : 1≤n) :
    Realized (k+8*n) (SingleAxis false) := by
  obtain ⟨b,c,d,u,v⟩ := a.size
  have f := v
  unfold Fits at f
  obtain ⟨X,w,p⟩ := measured_tail m (by omega : 1≤x) (by omega : t-2+4≤x+2*y)
  have q : ArmPrice false (socket x y) X true (4*n) := w.cost
  have r : ArmPrice false (reflected t (socket x y)) (reflected t X) true (4*n) := by
    have u := q.move (keepPose t)
    rw [show recolour (!tint (keepPose t).turn) true=true by
      change recolour (!tint (4:I)) true=true
      decide] at u
    exact u
  have g := w.safe a.high
  have s := attach_pair (fixed:=false) a.pay q r w.size
    ((card_image_of_injective _ (keepPose t).injective).trans w.size) g
    (strip (g:=keepPose t) a.sign g) (across_gap w.space)
  rw [show k+2*(4*n)=k+8*n by omega] at s
  refine ⟨_,s.close (by omega) ?_,preserving_single a.sign u m p v⟩
  rw [(main_result.2.2 _ h).1,(main_result.2.2 (k+8*n) (by omega)).1]
  omega

end Hex.Honey.FourArms
