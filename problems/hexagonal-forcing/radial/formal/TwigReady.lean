import TwigField

/-! A simultaneous lower bound on the base proves optimality at every prefix. The input sizes may be zero. -/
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

theorem Field.all (f : Field A L) (h : 3≤k) (d : A.card=H k)
    (s : Stand A (L.map (outlet ∘ Limb.port)) k) : All A k L := by
  induction L generalizing A k with
  | nil => exact s.end_at (by omega) d
  | cons e L ih =>
    intro X w n u
    have a : Apart (A \ (outlet e.port).area) X :=
      fun _ m _ v => f.gap e List.mem_cons_self _ m _ (w v)
    have b : ∀ y ∈ L.map (outlet ∘ Limb.port), Apart (outlet e.port).area y.area := by
      intro y m
      obtain ⟨v,t,rfl⟩ := List.mem_map.mp m
      exact ((List.pairwise_cons.mp f.separate).1 v t).1
    have z : Stand A (outlet e.port :: L.map (outlet ∘ Limb.port)) k := s
    refine ih (f.next w) (by omega) ?_ (z.add u.branch a b)
    rw [card_union_of_disjoint (disjoint_patch u.branch.clear a),d,u.mass,
      (main_result.2.2 _ h).1,(main_result.2.2 _ (by omega)).1]
    omega

def arrange (A : Finset Pt) : List Limb → Finset Pt
  | [] => A
  | e::L => arrange (A ∪ e.cells) L

def sizeOfArms (L : List Limb) := (L.map Limb.nodes).sum
def multisetOf (L : List Limb) := (L.map Limb.sizes).sum
def charges (L : List Limb) : Loads := L.map fun e => (tip e.port,35*e.nodes)

theorem sizeOf_cons : sizeOfArms (e::L)=e.nodes+sizeOfArms L := rfl

theorem charges_size (L : List Limb) : loadSize (charges L)=35*sizeOfArms L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [loadSize,charges,List.map_cons,List.sum_cons,sizeOf_cons,mul_add] at ih ⊢
    rw [ih]

theorem All.opt (f : All A k L) (p : ∀ e ∈ L, Pipe e.port e.cells e.nodes) :
    Optimal (arrange A L) (k+4*sizeOfArms L) := by
  induction L generalizing A k with
  | nil => simpa [arrange,sizeOfArms] using f.base
  | cons e L ih =>
    rw [arrange,sizeOf_cons,mul_add,← add_assoc]
    exact ih (f _ (Subset.refl _) _ (p _ List.mem_cons_self))
      (fun _ t => p _ (List.mem_cons_of_mem _ t))

def Off (A : Finset Pt) (L : List Limb) (M : Loads) :=
  OnBoard A M ∧ ∀ e ∈ L, OnBoard (A \ (outlet e.port).area) M

theorem Off.later (o : Off A (e::L) M) : Off (A ∪ X) L M := by
  refine ⟨fun _ h => mem_union_left _ (o.1 _ h),?_⟩
  intro r m b v
  obtain ⟨x,y⟩ := mem_sdiff.mp (o.2 _ (List.mem_cons_of_mem _ m) _ v)
  exact mem_sdiff.mpr ⟨mem_union_left _ x,y⟩

theorem Off.first (o : Off A (e::L) M) (f : Field A (e::L)) :
    OnBoard (A \ (outlet e.port).area) (charges L++M) := by
  intro b m
  rcases List.mem_append.mp m with h|h
  · obtain ⟨z,t,rfl⟩ := List.mem_map.mp h
    have y := (f.root _ (List.mem_cons_of_mem _ t)).1 (tip_in _)
    have d := ((List.pairwise_cons.mp f.separate).1 _ t).1.disj
    exact mem_sdiff.mpr ⟨y,fun a => disjoint_left.mp d a (tip_in _)⟩
  exact o.2 _ List.mem_cons_self _ h

end Radial
end Hex.Honey
