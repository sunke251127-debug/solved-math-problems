import RadialRun
import RadialImage
import HarborCross

/-! The connected seam of an arm is attached at a single old cell. Every other old cell is separated from the entire strip. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}

open ThreeArms (rise)
variable {G : List Pose}

def tip (g : Pose) := g.map 0
def rear (g : Pose) := g.map (1,0)
def outer (g : Pose) (n : ℕ) := insert (tip g) (ray g n)
def Bare (A : Finset Pt) (g : Pose) := spots A (outlet g).area={rear g}

theorem tip_in (g : Pose) : tip g ∈ (outlet g).area :=
  mem_image_of_mem g.map (show (0 : Pt) ∈ socket by decide +kernel)

theorem outer_map (g : Pose) (n : ℕ) :
    (insert 0 (column tile pitch n)).image g.map=outer g n := by
  rw [image_insert,ray_map]
  rfl

theorem tip_clear (g : Pose) (n : ℕ) : tip g ∉ ray g n :=
  fun i => disjoint_left.mp (arm_credit g n).clear (tip_in g) i

theorem outer_size (g : Pose) (n : ℕ) : (outer g n).card=35*n+1 := by
  rw [outer,card_insert_of_notMem (tip_clear _ _),ray_size]

theorem extra_room : Clear (socket.erase 0) tile pitch := by
  constructor
  · unfold Apart Adj
    decide +kernel
  · refine ⟨(-1,0),0,13,1,?_⟩
    decide +kernel

theorem enough_room (h : Apart (A \ (outlet g).area) (ray g n)) :
    Apart (A.erase (tip g)) (ray g n) := by
  have d := carry_gap g.chart (extra_room.gap n)
  rw [funext g.action,ray_map] at d
  intro x m y e w
  obtain ⟨b,t⟩ := mem_erase.mp m
  by_cases r : x ∈ (outlet g).area
  · apply d _ _ _ e w
    obtain ⟨p,a,rfl⟩ := mem_image.mp r
    exact mem_image_of_mem _ (mem_erase.mpr ⟨fun z => b (congrArg _ z),a⟩)
  exact h _ (mem_sdiff.mpr ⟨t,r⟩) _ e w

theorem Plan.good (c : Plan A G k) : Good A := ⟨_,c.lower,c.opt⟩

theorem Plan.sub (c : Plan A G k) (e : g ∈ G) : (outlet g).area ⊆ A :=
  (c.credit.site _ (List.mem_map.mpr ⟨_,e,rfl⟩)).2

theorem Plan.bare (c : Plan A G k) (e : g ∈ G) (r : Bare A g) :
    Harbors.Mouth A (outlet g).area (tip g) (rear g) := by
  refine ⟨c.good,win.mpr ?_,tip_in g,r,?_⟩
  · refine ⟨([(0,0),(0,1)],[(1,0)]),by decide +kernel,c.sub e,_,g.chart,?_,?_⟩
    · rw [funext g.action]
      change socket.image g.map=_
      exact congrArg (fun Z : Finset Pt => Z.image g.map) (by decide +kernel)
    · rw [funext g.action,r]
      simp [rear]
  · change (socket.image g.map).card=_
    rw [card_image_of_injective _ g.injective]
    decide +kernel

theorem Plan.union (c : Plan A (g::G) k) (n : ℕ) :
    A ∪ outer g n=A ∪ ray g n := by
  rw [outer,union_insert,insert_eq_of_mem (mem_union_left _ (c.sub List.mem_cons_self (tip_in g)))]

theorem Plan.dock (c : Plan A (g::G) k) (n : ℕ) : Dock A (outer g n) (tip g) := by
  have clear := enough_room (c.clear g List.mem_cons_self n)
  have e : ∀ x ∈ A, x ∈ outer g n → x=tip g := by
    intro x a b
    rcases mem_insert.mp b with r|r
    · exact r
    by_contra h
    exact clear _ (mem_erase.mpr ⟨h,a⟩) _ r (.inl rfl)
  have s : ∀ p ∈ A, ∀ q ∈ outer g n, Adj p q → p=tip g ∨ q=tip g := by
    intro p i q j d
    rcases mem_insert.mp j with r|r
    · exact .inr r
    left
    by_contra h
    exact clear _ (mem_erase.mpr ⟨h,i⟩) _ r (.inr d)
  have b : Good (A ∪ outer g n) := by rw [c.union n];exact (c.next n).good
  exact ⟨c.sub List.mem_cons_self (tip_in g),mem_insert_self ..,e,s,c.good.meets,
    induced b.meets (mem_insert_self ..) s e⟩

end Radial
end Hex.Honey
