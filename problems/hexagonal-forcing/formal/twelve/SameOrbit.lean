import TintAxis
import MeteredTail

/-! Two channels with the same colour label. The reflection fixes x and exchanges y and the negative coordinate sum. -/
namespace Hex.Honey.FourArms
open Finset ThreeArms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k n : ℕ}
variable {v p q : Pt}
open RangeProof
variable {t x y b c d : ℤ}

abbrev keepPose (t : ℤ) : Pose := ⟨(0,t),4,true⟩
def reflected (t : ℤ) (X : Finset Pt) := X.image (keepPose t).map
def doubled (t : ℤ) (A X : Finset Pt) := A ∪ (X ∪ reflected t X)

theorem keep_xy (t : ℤ) (p : Pt) : (keepPose t).map p=(p.1,t-(p.1+p.2)) := by
  simp [Pose.map,Chart.rot,Prod.ext_iff]
  omega

theorem reflected_reflected (t : ℤ) (X : Finset Pt) : reflected t (reflected t X)=X := by
  unfold reflected
  rw [image_image]
  have h : (keepPose t).map ∘ (keepPose t).map=id := by
    funext p
    simp [Function.comp_apply,keep_xy,Prod.ext_iff]
    omega
  rw [h,image_id]

theorem keep_both (e : reflected t A=A) (X : Finset Pt) :
    AxisSign false (doubled t A X) := by
  refine ⟨keepPose t,rfl,(by change (!tint (4:I))=false;decide),?_⟩
  have w (Y Z) : reflected t (Y ∪ Z)=reflected t Y ∪ reflected t Z := image_union _ _
  change _=reflected t _
  rw [doubled,w,w,e,reflected_reflected,union_comm (reflected t X)]

theorem across_gap (a : sector (t-2) X) : Apart X (reflected t X) := by
  intro p i q j w
  obtain ⟨r,l,rfl⟩ := mem_image.mp j
  have := a p i
  have := a r l
  have z := gap (w.imp Eq.symm Adj.symm)
  rw [keep_xy] at z
  omega

theorem flipped_ranges (a : Measure X x y n) (t : ℤ) :
    Bounds (reflected t X) (x+2) (x+2+11*n) (t-(x+y+1+13*n)) (t-(x+y+2))
      (t-(y+1+2*n)) (t-(y-2)) := by
  unfold Measure at a
  unfold reflected
  refine ⟨?_,a.2.2.sub ?_,a.2.1.sub ?_⟩
  · have h := a.1.add (t:=0) (q:=Prod.fst) (G:=(keepPose t).map)
      (by intro p;simp only [keep_xy,zero_add])
    simpa only [zero_add] using h
  · intro p
    simp only [keep_xy,SumXY]
  intro p
  simp only [keep_xy,SumXY]
  omega

end Hex.Honey.FourArms
