import TwigReady
import RadialPulse

/-! The change at an arbitrary branch is additive in the multiset of its rooted subtree sizes. Keeping one term on the left avoids subtraction at empty ports. -/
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

def contribution (h j : ℕ) (t : Gauge) :=
  6*t {2}+twin h (35*j-13) t+twin h (35*j) t

def ink (h : ℕ) (U : Multiset ℕ) (t : Gauge) :=
  (U.map (fun j => contribution h j t)).sum

def feesAt (L : List Limb) (t : Gauge) :=
  (L.map (fun e => t {2+35*e.nodes})).sum

theorem ink_sum (h : ℕ) (U V : Multiset ℕ) (t : Gauge) :
    ink h (U+V) t=ink h U t+ink h V t := by
  rw [ink,Multiset.map_add,Multiset.sum_add]
  rfl

theorem ink_cons (h j : ℕ) (U : Multiset ℕ) (t : Gauge) :
    ink h (j ::ₘ U) t=contribution h j t+ink h U t := by
  rw [ink,Multiset.map_cons,Multiset.sum_cons]
  rfl

structure Grown (e : Limb) : Prop where
  pipe : Pipe e.port e.cells e.nodes
  number : e.sizes.card=e.nodes
  update : ∀ {A k}, Inlay A k e.port e.cells →
    ∀ {M}, OnBoard (A \ (outlet e.port).area) M →
    ∀ (t : Gauge), LinearPair t →
    value (A ∪ e.cells) M t + t {2+35*e.nodes} =
      value A ((tip e.port,35*e.nodes)::M) t + t {2} +
      ink (A.card+35*e.nodes+loadSize M) e.sizes t

def leafSlot (g : Pose) : Limb := ⟨g,∅,0,0⟩

theorem vacant_slot (g : Pose) : Grown (leafSlot g) := by
  refine ⟨Pipe.empty g,rfl,?_⟩
  intro A k _ M _ t _
  simp only [leafSlot,union_empty,mul_zero,zero_charge,add_zero,ink,
    Multiset.map_zero,Multiset.sum_zero]

theorem Field.evaluate (p : Field A L) (h : 3≤k) (s : All A k L)
    (r : ∀ e ∈ L, Grown e) (v : Off A L M) (t : Gauge) (lt : LinearPair t) :
    value (arrange A L) M t + feesAt L t =
      value A (charges L++M) t + L.length*t {2} +
      ink (A.card+35*sizeOfArms L+loadSize M) (multisetOf L) t := by
  induction L generalizing A k with
  | nil => simp [arrange,charges,feesAt,ink,multisetOf]
  | cons e L ih =>
    have a := p.first h s
    have g := r e List.mem_cons_self
    have d := disjoint_patch g.pipe.branch.clear a.vacant
    have u := g.update a (v.first p) t lt
    have f := ih (p.next (Subset.refl _)) (show 3≤k+4*e.nodes by omega)
      (s _ (Subset.refl _) _ g.pipe) (fun _ m => r _ (List.mem_cons_of_mem _ m)) v.later
    have b : (A ∪ e.cells).card+35*sizeOfArms L+loadSize M =
        A.card+35*sizeOfArms (e::L)+loadSize M := by
      rw [card_union_of_disjoint d,g.pipe.mass,sizeOf_cons]
      omega
    have z : A.card+35*e.nodes+loadSize (charges L++M)=
        A.card+35*sizeOfArms (e::L)+loadSize M := by
      rw [add_loads,charges_size,sizeOf_cons]
      omega
    rw [b] at f
    rw [z] at u
    have me : multisetOf (e::L)=e.sizes+multisetOf L := rfl
    have ch : charges (e::L)++M=(tip e.port,35*e.nodes)::(charges L++M) := rfl
    have cost : feesAt (e::L) t=t {2+35*e.nodes}+feesAt L t := rfl
    rw [arrange,cost,ch,List.length_cons,Nat.succ_mul L.length (t {2}),me,ink_sum]
    omega

end Radial
end Hex.Honey
