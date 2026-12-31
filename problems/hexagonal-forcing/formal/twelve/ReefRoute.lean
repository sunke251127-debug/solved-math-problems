import ReefThird

/-! Normalize an ordered triple by one symmetry. Even the two neutral arms now have different lengths. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Reef
open Frontier Charge Trio
variable {Z W : Stock} {D : List Pt} {m : ℕ} {R : Matrix m}
  {L : List Tag} {P : List (Fin m × Bool)} {U : List Seats} {G : List Pose}
  {f : V → Fin m} {pick : Fin m → Seat}

def Allowed (D : List Pt) (U : List Seats) (G : List Pose) (s t u : Seat) :=
  ∃ v ∈ U, ∃ g ∈ G, aligned D D g=true ∧ Aligned3 v s t u g

instance (s t u : Seat) : Decidable (Allowed D U G s t u) := by
  unfold Allowed
  infer_instance

def Pass (D : List Pt) (L : List Tag) (P : List (Fin m × Bool))
    (pick : Fin m → Seat) (U : List Seats) (G : List Pose) :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P,
    Price3 2 false L x y z → Allowed D U G (pick x.1) (pick y.1) (pick z.1)

def Route (Z : Stock) (D : List Pt) : Prop :=
  ∀ (E : World) ⦃j : E.Area⦄ ⦃t u w : E.Gate⦄, Optimal E.A 10 → E.TripleRate j t u w 2 false →
    Attached E j t u w → Congruent D.toFinset (E.clip j) → Within Z E.A

theorem routed (id : Identified D R f) (check : Pruned R 0 L P)
    (loc : ∀ w ∈ P, SeatsAt D f [w] [pick w.1]) (screen : Pass D L P pick U G)
    (use : ∀ p ∈ U, Balcony Z D p) : Route Z D := by
  intro E j t u w a h sides e
  obtain ⟨_,F,e⟩ := e
  obtain ⟨C,rfl⟩ := id
  have hk : 3≤10 := by decide
  have o := E.optimal_compact hk a j
  obtain ⟨K,l⟩ := E.placed_key o C F e.symm
  obtain ⟨m,n,p,q⟩ := check.triple K hk a h
  obtain ⟨s,d,ht⟩ := E.display_from_blocks o e.symm (loc _ m) l
    (List.mem_singleton_self _) h.first
  obtain ⟨r,c,hu⟩ := E.display_from_blocks o e.symm (loc _ n) l
    (List.mem_singleton_self _) (mem_filter.mp h.second).1
  obtain ⟨y,i,hw⟩ := E.display_from_blocks o e.symm (loc _ p) l
    (List.mem_singleton_self _) (mem_filter.mp h.third).1
  rw [List.mem_singleton] at d c i
  subst s r y
  obtain ⟨v,r,g,_,eq,alt⟩ := screen _ m _ n _ p q
  have im : E.clip j=D.toFinset.image (F.comp g.chart).f := by
    change E.clip j=D.toFinset.image (F.f ∘ g.chart.f)
    have w := same_iff.mp eq
    rw [map_list] at w
    rw [e,← image_image,funext g.action,w]
  have y := use v r
  obtain ⟨x,u,w⟩ := alt
  exact sides.showcase im (E.show_move ht x) (E.show_move hu u) (E.show_move hw w) y

theorem Route.mono (a : Route Z D) (m : ∀ C ∈ Z, C ∈ W) : Route W D := by
  intro E j t u w q h v e
  obtain ⟨B,b,r⟩ := a E q h v e
  exact ⟨B,m B b,r⟩

end Grow.Saddle.Gauge.Reef
end Hex.Honey
