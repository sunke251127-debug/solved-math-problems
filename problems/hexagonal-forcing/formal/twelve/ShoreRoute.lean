import NinthSides
import TwoMarks

/-! Place both certified sides with a single orientation of the recovered middle, irrespective of the order of the original graph. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
open Frontier Charge
variable {S Z W : Stock} {D : List Pt} {m : ℕ} {R : Matrix m} {L : List Tag}
  {P : List (Fin m × Bool)} {U : List (Seat × Seat)} {G : List Pose}
  {f : V → Fin m} {pick : Fin m → Seat}

def Route (S Z : Stock) (D : List Pt) : Prop :=
  ∀ (E : World) ⦃j : E.Area⦄ ⦃t u : E.Gate⦄, Optimal E.A 10 → 2 ≤ E.target j →
    t ∈ E.zeroPorts j → u ∈ E.zeroPorts j → t≠u → E.TwoSides j t u S S →
    Congruent D.toFinset (E.clip j) → Within Z E.A

theorem routed (id : Identified D R f) (check : Charge.Verified D R 0 L P)
    (loc : ∀ w ∈ P, SeatsAt D f [w] [pick w.1]) (screen : PairScreen D L P pick U G)
    (use : ∀ p ∈ U, JoinsAt Z D p.1 p.2 S S) : Route S Z D := by
  intro E j t u a h v z ne sides e
  obtain ⟨_,F,e⟩ := e
  obtain ⟨C,rfl⟩ := id
  have hk : 3≤10 := by decide
  have o := E.optimal_compact hk a j
  obtain ⟨K,l⟩ := E.placed_key o C F e.symm
  obtain ⟨m,n,q⟩ := check.toMenu.free_pair (n:=2) K hk a h v z ne
  obtain ⟨s,w,ht⟩ := E.display_from_blocks o e.symm (loc _ m) l
    (List.mem_singleton_self _) (mem_filter.mp v).1
  obtain ⟨r',p,hu⟩ := E.display_from_blocks o e.symm (loc _ n) l
    (List.mem_singleton_self _) (mem_filter.mp z).1
  rw [List.mem_singleton] at w p
  subst s r'
  obtain ⟨ab,mem,U,_,eq,alt⟩ := (screen _ m _ n).resolve_right (not_not.mpr q)
  have im : E.clip j=D.toFinset.image (F.comp U.chart).f := by
    change E.clip j=D.toFinset.image (F.f ∘ U.chart.f)
    have w := same_iff.mp eq
    rw [map_list] at w
    rw [e,← image_image,funext U.action,w]
  rcases alt with ⟨w,p⟩|⟨w,p⟩
  · exact sides.locate im (E.show_move ht w) (E.show_move hu p) (use _ mem)
  exact sides.swap.locate im (E.show_move hu w) (E.show_move ht p) (use _ mem)

theorem Route.mono (a : Route S Z D) (m : ∀ C ∈ Z, C ∈ W) : Route S W D := by
  intro E j t u q h v z ne sides e
  obtain ⟨B,b,r⟩ := a E q h v z ne sides e
  exact ⟨B,m B b,r⟩

end Grow.Saddle.Gauge

end Hex.Honey
