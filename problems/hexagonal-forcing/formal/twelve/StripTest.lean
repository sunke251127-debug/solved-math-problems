import ForkTrace
import ForkObstacle
import BoxBase2
import BoxBase6

/-! A five-column strip of a two-arm construction is unchanged by any number of exterior steps. These tests use only the strip. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

open Grow
variable {L R : List Pt} {u : Pt}

def Band (A : Finset Pt) (R : List Pt) :=
  ∀ x ∈ A, 0≤x.1 → x.1≤4 → x ∈ R

def Fits (L R : List Pt) (g : Pose) : Bool :=
  L.all fun x => decide (0≤(g.map x).1 → (g.map x).1≤4 → g.map x ∈ R)

theorem fits_exact (p : Band A R) (d : ∀ x ∈ L, g.map x ∈ A) :
    Fits L R g=true := List.all_eq_true.mpr (fun x m => decide_eq_true (p _ (d x m)))

def baseCross : List Pt := [(1,0),(0,1),(-1,0),(0,-1)]

def OnlyHome (R L : List Pt) :=
  ∀ y ∈ R, y.1=2 → ∀ x ∈ L, ∀ i : I, ∀ b : Bool,
    Fits L R (target x y i b)=true → aligned L R (target x y i b)=true

set_option maxHeartbeats 18000000
set_option maxRecDepth 8500

theorem block_cross : ∀ y ∈ BoxBase6.cells, y.1=2 →
    ∀ i : I, ∀ b : Bool, Fits baseCross BoxBase6.cells (target 0 y i b)≠true := by
  decide +kernel

theorem cross_strip (p : Band A BoxBase6.cells) (y : g.map 0 ∈ A) (z : (g.map 0).1=2)
    (d : ∀ x ∈ baseCross, g.map x ∈ A) : False := by
  have e := block_cross _ (p _ y (by omega) (by omega)) z g.turn g.mirror
  rw [← mapped g 0] at e
  exact e (fits_exact p d)

theorem strip_unique (test : OnlyHome R L) (p : Band A R) (a : B ⊆ A)
    (r : Congruent L.toFinset B) (y : u ∈ B) (z : u.1=2) : B=R.toFinset := by
  obtain ⟨g,e⟩ := Congruent.pose_iff.mp r
  rw [e] at y
  obtain ⟨x,m,rfl⟩ := mem_image.mp y
  have l := List.mem_toFinset.mp m
  have d : ∀ x ∈ L, g.map x ∈ A := fun x t => a (e.symm ▸
    mem_image_of_mem g.map (List.mem_toFinset.mpr t))
  have f := test _ (p _ (d x l) (by omega) (by omega)) z x l g.turn g.mirror
  rw [← mapped g x] at f
  have w := same_iff.mp (f (fits_exact p d))
  rwa [map_list,← e] at w

end Ternary

end Hex.Honey
