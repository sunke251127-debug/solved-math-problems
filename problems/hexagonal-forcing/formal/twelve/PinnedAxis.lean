import SignCarrier
import DuoRigid
import GridRun4

/-! A local obstruction for regions with four ports and defect two. No preserving reflection of their truncation fixes a cell in it. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Grow

def Pinned (A : Finset Pt) :=
  ∃ g : Pose, g.mirror=true ∧ (!tint g.turn)=false ∧ A=A.image g.map ∧
    ∃ p ∈ A, g.map p=p

theorem Pinned.slide (a : Pinned A) (e : Congruent A B) : Pinned B := by
  obtain ⟨g,rfl⟩ := Congruent.pose_iff.mp e
  obtain ⟨r,u,t,h,p,m,f⟩ := a
  refine ⟨g.axisImage r,rfl,by rw [Pose.axis_colour,t],?_,g.map p,mem_image_of_mem _ m,?_⟩
  · rw [image_image,Pose.axis_map u,← image_image,← h]
  exact (congrFun (Pose.axis_map u g) p).trans (congrArg g.map f)

theorem no_pin_four (v : Within grid4 A) : ¬Pinned A := by
  obtain ⟨L,m,e⟩ := v
  intro a
  obtain ⟨g,h,c,y,p,f,b⟩ := a.slide e.symm
  have x : aligned L L g=true := same_iff.mpr (by rw [map_list,← y])
  rw [retaining g b,h] at x
  have w : ∀ B ∈ grid4, ∀ q ∈ B, ∀ i : I, (!tint i)=false →
      aligned B B (retain q i true)≠true := by decide +kernel
  exact w L m p (List.mem_toFinset.mp f) g.turn c x

end Hex.Honey
