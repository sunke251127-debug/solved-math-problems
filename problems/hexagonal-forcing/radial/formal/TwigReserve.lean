import TwigPark
import TwigPermit

/-! From independent reservations to a simultaneous geometric witness with prescribed numbers of pieces at all ports. -/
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
variable {R S T : Multiset ℕ} {G : List Pose} {V : List ℕ}

structure Bay where
  port : Pose
  cells : Finset Pt

def parted (x y : Bay) := Apart x.cells y.cells

structure Grid (A : Finset Pt) (B : List Bay) : Prop where
  clean : ∀ b ∈ B, freeAt A b.port b.cells
  split : B.Pairwise parted

inductive Request : List Bay → List ℕ → Multiset ℕ → Prop
  | nil : Request [] [] 0
  | cons {p X i R B V S} : Permit p X i R → Request B V S →
      Request (⟨p,X⟩::B) (i::V) (R+S)

variable {J : List Bay}

def stay (e : Limb) (b : Bay) := e.port=b.port ∧ e.cells ⊆ b.cells

structure Booked (L : List Limb) (J : List Bay) (V : List ℕ) (R : Multiset ℕ) : Prop where
  ports : L.map Limb.port=J.map Bay.port
  counts : L.map Limb.nodes=V
  sizes : multisetOf L=R
  placed : ∀ e ∈ L, Grown e ∧ ∃ b ∈ J, stay e b
  split : L.Pairwise fun e f => Apart e.cells f.cells

theorem Request.book (r : Request J V R) (s : J.Pairwise parted) :
    ∃ L, Booked L J V R := by
  induction r with
  | nil => exact ⟨[],rfl,rfl,rfl,fun _ m => False.elim (List.not_mem_nil m),List.Pairwise.nil⟩
  | @cons p X i R J V S b _ ih =>
    obtain ⟨a,w⟩ := List.pairwise_cons.mp s
    obtain ⟨e,u,o,d,l,c⟩ := b
    obtain ⟨L,g⟩ := ih w
    refine ⟨e::L,?_,?_,?_,?_,List.pairwise_cons.mpr ⟨?_,g.split⟩⟩
    · rw [List.map_cons,List.map_cons,o,g.ports]
    · rw [List.map_cons,l,g.counts]
    · change e.sizes + multisetOf L=_
      rw [c,g.sizes]
    · intro f m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨u,_,List.mem_cons_self,o,d⟩
      obtain ⟨v,h,b,t⟩ := g.placed f m
      exact ⟨v,h,List.mem_cons_of_mem _ b,t⟩
    intro f m
    obtain ⟨_,h,b,t⟩ := g.placed f m
    exact fun _ y _ z => a h b _ (d y) _ (t.2 z)

theorem Booked.field (q : Booked L J V R) (p : Park A (J.map Bay.port) k)
    (s : Grid A J) : Field A L := by
  refine ⟨?_,?_,?_⟩
  · intro e m
    exact p.root _ (q.ports ▸ List.mem_map_of_mem m)
  · intro e m
    obtain ⟨_,b,d,x,y⟩ := q.placed e m
    rw [x]
    exact (s.clean b d).restrict (Subset.refl _) y
  have z := p.clear
  rw [← q.ports,List.pairwise_map] at z
  exact z.and q.split

end Radial
end Hex.Honey
