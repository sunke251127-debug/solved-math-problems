import TrioVenue
import TrioTariff

/-! Normalize the three placements by one symmetry of the centre, reordering only interchangeable branches. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Trio
open Frontier Charge
variable {S Z W : Stock} {D : List Pt} {n m : ℕ} {b : Bool} {R : Matrix m}
  {L : List Tag} {P : List (Fin m × Bool)} {U : List Seats} {G : List Pose}
  {f : V → Fin m} {pick : Fin m → Seat}

def Aligned3 (v : Seats) (s t u : Seat) (g : Pose) :=
  markFit v.1 s g=true ∧ markFit v.2.1 t g=true ∧ markFit v.2.2 u g=true

instance (v : Seats) (s t u : Seat) (g : Pose) : Decidable (Aligned3 v s t u g) := by
  unfold Aligned3
  infer_instance

def Alternatives (b : Bool) (v : Seats) (s t u : Seat) (g : Pose) :=
  Aligned3 v s t u g ∨ Aligned3 v s u t g ∨ b=true ∧
    (Aligned3 v t s u g ∨ Aligned3 v t u s g ∨ Aligned3 v u s t g ∨ Aligned3 v u t s g)

instance (v : Seats) (s t u : Seat) (g : Pose) : Decidable (Alternatives b v s t u g) := by
  unfold Alternatives
  infer_instance

def Allowed (b : Bool) (D : List Pt) (U : List Seats) (G : List Pose) (s t u : Seat) :=
  ∃ v ∈ U, ∃ g ∈ G, aligned D D g=true ∧ Alternatives b v s t u g

instance (s t u : Seat) : Decidable (Allowed b D U G s t u) := by
  unfold Allowed
  infer_instance

def Pass (D : List Pt) (n : ℕ) (b : Bool) (L : List Tag) (P : List (Fin m × Bool))
    (pick : Fin m → Seat) (U : List Seats) (G : List Pose) :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P,
    Price3 n b L x y z → Allowed b D U G (pick x.1) (pick y.1) (pick z.1)

def Route3 (S Z : Stock) (n : ℕ) (b : Bool) (D : List Pt) : Prop :=
  ∀ (E : World) ⦃j : E.Area⦄ ⦃t u w : E.Gate⦄, Optimal E.A 10 → E.TripleRate j t u w n b →
    Arrangement E j t u w S → Congruent D.toFinset (E.clip j) → Within Z E.A

theorem routed3 (same : b=true → S=add6)
    (id : Identified D R f) (check : Pruned R 0 L P)
    (loc : ∀ w ∈ P, SeatsAt D f [w] [pick w.1]) (screen : Pass D n b L P pick U G)
    (use : ∀ p ∈ U, Gallery S Z D p) : Route3 S Z n b D := by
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
  rcases alt with ⟨x,u,w⟩|⟨x,w,u⟩|⟨hb,hb'⟩
  · exact sides.showcase im (E.show_move ht x) (E.show_move hu u) (E.show_move hw w) y
  · exact sides.last.showcase im (E.show_move ht x) (E.show_move hw w) (E.show_move hu u) y
  have et := same hb
  subst S
  rcases hb' with ⟨u,x,w⟩|⟨u,w,x⟩|⟨w,x,u⟩|⟨w,u,x⟩
  · exact sides.first.showcase im (E.show_move hu u) (E.show_move ht x) (E.show_move hw w) y
  · exact sides.first.last.showcase im (E.show_move hu u) (E.show_move hw w) (E.show_move ht x) y
  · exact sides.last.first.showcase im (E.show_move hw w) (E.show_move ht x) (E.show_move hu u) y
  exact sides.last.first.last.showcase im (E.show_move hw w) (E.show_move hu u) (E.show_move ht x) y

theorem Route3.mono (a : Route3 S Z n b D) (m : ∀ C ∈ Z, C ∈ W) : Route3 S W n b D := by
  intro E j t u w q h sides e
  obtain ⟨B,b,r⟩ := a E q h sides e
  exact ⟨B,m B b,r⟩

end Grow.Saddle.Gauge.Trio
end Hex.Honey
