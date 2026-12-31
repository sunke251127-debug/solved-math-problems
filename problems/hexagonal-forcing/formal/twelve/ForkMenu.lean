import ForkDraw

/-! A simultaneous three-port certificate supplies a covering chart for every optimal fork. -/
namespace Hex.Honey
open Finset Frontier Grow Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {k m n : ℕ} {D : World} {i j r : D.Area} {t u w : D.Gate} {c : Bool}
variable {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}


namespace World
variable {B : List Trio} {G : List Pose} {f : V → Fin m} {pick : Fin m → Seat}
    {A : List Pt} {F : Chart c} {Z : Stock}

def CoversTrio (A : List Pt) (L : List Tag) (P : List (Fin m × Bool))
    (pick : Fin m → Seat) (Z : Stock) :=
  ∀ z ∈ P, ∀ x ∈ P, ∀ y ∈ P, FreeTriple 2 L z x y →
    UsableTrio A Z (pick z.1) (pick x.1) (pick y.1)

theorem cover_trios (screen : TriScreen A L P pick B G)
    (q : ∀ v ∈ B, TriJoin Z A v) :
    CoversTrio A L P pick Z := by
  intro z h x r y w f
  obtain ⟨v,j,g,_,a,t⟩ := (screen z h x r y w).resolve_left (not_not.mpr f)
  exact ⟨v,g,q _ j,a,t⟩

theorem covered_fork (a : Optimal D.A 12) (u : D.Tree12 r .fork6)
    (e : Congruent A.toFinset (D.clip r)) (id : Identified A R f) (check : Verified A R 0 L P)
    (loc : ∀ w ∈ P, SeatsAt A f [w] [pick w.1]) (v : CoversTrio A L P pick Z) :
    Within Z D.A := by
  obtain ⟨z⟩ := D.fork_ports a u
  obtain ⟨_,F,d⟩ := e
  obtain ⟨C,rfl⟩ := id
  have hk : 3≤12 := by decide
  have o := D.optimal_compact hk a r
  obtain ⟨K,l⟩ := D.placed_key o C F d.symm
  have m : (2:ℤ) ≤ D.target r := (D.fork_size a u).1.ge
  obtain ⟨j,b,h,w⟩ := check.toMenu.free_triple K hk a m z.leg.link z.leftZero z.rightZero
    z.lt z.rt z.split
  obtain ⟨s,i,hs⟩ := D.display_from_blocks o d.symm (loc _ j) l (List.mem_singleton_self _) z.leg.link
  obtain ⟨t,p,ht⟩ := D.display_from_blocks o d.symm (loc _ b) l (List.mem_singleton_self _) z.westEdge.joint
  obtain ⟨r',q,hu⟩ := D.display_from_blocks o d.symm (loc _ h) l (List.mem_singleton_self _) z.eastEdge.joint
  rw [List.mem_singleton] at i p q
  subst s t r'
  exact z.at_route a u d hs ht hu (v _ j _ b _ h w)

end World

end Hex.Honey
