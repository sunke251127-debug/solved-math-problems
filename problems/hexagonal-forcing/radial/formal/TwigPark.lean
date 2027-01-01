import TwigReady

/-! Simultaneous sockets with no assumption that their rays extend forever. -/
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

def apartPorts (g r : Pose) := Apart (outlet g).area (outlet r).area

structure Park (A : Finset Pt) (G : List Pose) (k : ℕ) : Prop where
  stand : Stand A (G.map outlet) k
  low : 3≤k
  size : A.card=H k
  root : ∀ g ∈ G, baseAt A g
  clear : G.Pairwise apartPorts

variable {G : List Pose}

theorem Park.opt (p : Park A G k) : Optimal A k := by
  induction G with
  | nil => exact p.stand.end_at (by have := p.low;omega) p.size
  | cons g G ih =>
    have z : Stand A (outlet g :: G.map outlet) k := p.stand
    have r := List.pairwise_cons.mp p.clear
    have s : ∀ y ∈ G.map outlet, Apart (outlet g).area y.area := by
      intro y h
      obtain ⟨w,m,rfl⟩ := List.mem_map.mp h
      exact r.1 w m
    have v := z.add (Pipe.empty g).branch (fun _ _ x m => False.elim (notMem_empty x m)) s
    simp only [union_empty,Nat.mul_zero,Nat.add_zero] at v
    exact ih ⟨v,p.low,p.size,fun _ m => p.root _ (List.mem_cons_of_mem g m),r.2⟩

end Radial
end Hex.Honey
