import TwigSpace

/-! Expose the three child ports without changing the surrounding geometry. The parent port is isolated from all child ports. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}
variable {r u : Pose} {l : ℕ} {e f : Limb} {L : List Limb}
open Twig
variable {Z X' Y' Z' : Finset Pt} {a b c : ℕ} {w : Limb}

theorem tip_checks (r : Pose) (p : r ∈ arms) :
    baseAt tile r ∧ Apart (outlet r).area socket := by
  simp only [arms,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl|rfl
  all_goals
    unfold baseAt Bare Apart Adj
    decide +kernel

theorem arm_placement (g : Pose) (p : r ∈ arms) :
    baseAt (head g) (attach g r) ∧ Apart (outlet (attach g r)).area (outlet g).area := by
  obtain ⟨⟨s,h⟩,d⟩ := tip_checks r p
  rw [baseAt,Bare,attach_area,attach_rear,head]
  refine ⟨⟨image_subset_image s,?_⟩,?_⟩
  · rw [← funext g.action,spots_image,show spots tile (outlet r).area={rear r} from h,image_singleton]
  rw [show (outlet g).area=socket.image g.map from rfl,← funext g.action]
  exact carry_gap g.chart d

theorem apart_ports (g : Pose) (p : Apart (outlet r).area (outlet u).area) :
    Apart (outlet (attach g r)).area (outlet (attach g u)).area := by
  rw [attach_area,attach_area,← funext g.action]
  exact carry_gap g.chart p

theorem head_placed (s : freeAt A g U) (d : head g ⊆ U) (p : r ∈ arms) :
    baseAt (A ∪ head g) (attach g r) := by
  obtain ⟨⟨v,t⟩,h⟩ := arm_placement g p
  have q : Apart (outlet (attach g r)).area A := by
    apply Apart.symm
    intro x u y m
    by_cases i : x ∈ (outlet g).area
    · exact h.symm _ i _ m
    exact s _ (mem_sdiff.mpr ⟨u,i⟩) _ (d (v m))
  rw [union_comm]
  exact ⟨v.trans subset_union_left,t.expand q⟩

theorem Inlay.step (p : Inlay A k g X) (d : head g ⊆ X) : Step A g := by
  refine ⟨⟨_,p.low,p.original⟩,p.atPort.1,p.atPort.2,?_,?_⟩
  · rw [one_step]
    exact p.vacant.restrict (Subset.refl _) d
  exact ⟨k+4*1,by have := p.low;omega,
    p.accepts _ (by rw [one_step];exact d) 1 ⟨arm_credit g 1,ray_size g 1⟩⟩

def bud (g : Pose) (e f w : Limb) : Limb :=
  let j := 1+e.nodes+f.nodes+w.nodes
  ⟨g,packCells (head g) e.cells f.cells w.cells,j,j ::ₘ (e.sizes+(f.sizes+w.sizes))⟩

structure Crown (g : Pose) (e f w : Limb) : Prop where
  first : e.port=attach g g0
  second : f.port=attach g g1
  third : w.port=attach g g2
  space : Space g e.cells f.cells w.cells

end Radial
end Hex.Honey
