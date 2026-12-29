import PinnedAxis
import TrineRead

/-! Of the six truncations of a four-port centre only one has a colour-preserving axis. For that chart two external cells on the axis meet every possible three-way mark. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Grow

def poleMarks : List Pt := [(3,7),(6,1)]

def aimed (x y : Pt) (i : I) : Pose :=
  ⟨y-Chart.rot i (x.2,x.1),i,true⟩

set_option maxHeartbeats 16000000
set_option maxRecDepth 8000

theorem pole_table : ∀ L ∈ grid4, L≠[] ∧
    ∀ y ∈ L, ∀ i : I, (!tint i)=false →
      aligned L L (aimed (L.headD 0) y i)=true →
      inspect3 L poleMarks=true ∧
      ∀ x ∈ poleMarks, (aimed (L.headD 0) y i).map x=x := by
  decide +kernel

theorem pole_marks {L : List Pt} (v : L ∈ grid4) (m : g.mirror=true)
    (s : (!tint g.turn)=false) (e : L.toFinset=L.toFinset.image g.map) :
    inspect3 L poleMarks=true ∧ ∀ x ∈ poleMarks, g.map x=x := by
  obtain ⟨n,w⟩ := pole_table L v
  have a : L.headD 0 ∈ L := by cases L <;> simp_all
  have b : g.map (L.headD 0) ∈ L := List.mem_toFinset.mp
    (e.symm ▸ mem_image_of_mem g.map (List.mem_toFinset.mpr a))
  have r : g=aimed (L.headD 0) (g.map (L.headD 0)) g.turn := by
    cases g
    simp_all only [Pose.map,aimed,if_true,add_sub_cancel_right]
  have x : aligned L L g=true := same_iff.mpr (by rw [map_list,← e])
  have z := w _ b g.turn s
  rw [← r] at z
  exact z x

end Hex.Honey
