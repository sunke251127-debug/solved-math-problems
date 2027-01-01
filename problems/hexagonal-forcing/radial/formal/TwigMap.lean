import TwigReserve

/-! Linear number of clearance tests for a specified grid. A tag for each cell rules out contacts between reservations. No assumption on the correctness of the tag function is needed. -/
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

def tag (u : ℕ) (x : Pt) :=
  (u >>> (5*(128*(x.1+48).toNat+(x.2+48).toNat)))%32

def Beacon (u i : ℕ) (b : Bay) :=
  2≤i ∧ ∀ x ∈ b.cells, tag u x=i ∧ ∀ d : I, let y := x+dir d
    tag u y=0 ∨ tag u y=i ∨ (tag u y=1 ∧ y ∈ (outlet b.port).area)

variable {i j : ℕ} {b c : Bay} {J : List Bay}

theorem Beacon.free (p : Beacon k i b) (q : ∀ x ∈ A, tag k x=1) :
    freeAt A b.port b.cells := by
  apply Apart.symm
  intro x e y u r
  obtain ⟨s,t⟩ := mem_sdiff.mp u
  have m := q y s
  obtain ⟨a,v⟩ := p.2 x e
  have h := p.1
  rcases r with rfl|⟨d,rfl⟩
  · omega
  rcases v d with l|l|l
  · omega
  · omega
  exact t l.2

theorem Beacon.other (p : Beacon k i b) (q : Beacon k j c) (h : i<j) :
    parted b c := by
  intro x e y u r
  obtain ⟨a,v⟩ := p.2 x e
  have m := (q.2 y u).1
  have n := q.1
  rcases r with rfl|⟨d,rfl⟩
  · omega
  rcases v d with l|l|l
  · omega
  · omega
  have := l.1
  omega

def Tags (u : ℕ) : ℕ → List Bay → Prop
  | _, [] => True
  | i, b::J => Beacon u i b ∧ Tags u (i+1) J

theorem Tags.later (p : Tags k i J) (m : b ∈ J) :
    ∃ j, i≤j ∧ Beacon k j b := by
  induction J generalizing i with
  | nil => contradiction
  | cons c J ih =>
    rw [Tags] at p
    rcases List.mem_cons.mp m with rfl|v
    · exact ⟨i,le_refl _,p.1⟩
    obtain ⟨j,u,h⟩ := ih p.2 v
    exact ⟨j,by omega,h⟩

theorem Tags.split (p : Tags k i J) : J.Pairwise parted := by
  induction J generalizing i with
  | nil => exact List.Pairwise.nil
  | cons b J ih =>
    rw [Tags] at p
    refine List.pairwise_cons.mpr ⟨?_,ih p.2⟩
    intro c v
    obtain ⟨j,u,s⟩ := p.2.later v
    exact p.1.other s (by omega)

theorem Tags.grid (p : Tags k i J) (q : ∀ x ∈ A, tag k x=1) : Grid A J := by
  refine ⟨?_,p.split⟩
  intro b v
  obtain ⟨_,_,t⟩ := p.later v
  exact t.free q

end Radial
end Hex.Honey
