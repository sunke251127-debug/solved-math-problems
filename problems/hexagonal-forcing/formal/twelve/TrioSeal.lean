import TrioMake
import TrioVenue
import ShoreCount

/-! A congruence carries the centre and the three caps labelled by the sizes of the pieces beyond them. This also detects symmetries that would exchange equal arms. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Trio
open Shores Books
variable {A B X Y Z S T U : Finset Pt} {a b c e k l m n : ℕ} {p q r : Pt}
  {s t u : Seat} {D E : List Pt} {L M N : List Panel} {x y z : Panel}
  {g : Pose} {f : Bool} {F : Chart f}
variable {v w : Seats} {I J K : Finset Pt} {G : List Pose}

abbrev Trace (A : Finset Pt) (D : List Pt) (v : Seats) (X Y Z : Finset Pt) :=
  Triad 24 20 A D.toFinset (cap v.1) (cap v.2.1) (cap v.2.2) X Y Z

structure Marked (n : ℕ) (A : Finset Pt) (D : List Pt) (v : Seats) (X Y Z : Finset Pt) : Prop where
  trace : Trace A D v X Y Z
  left : X.card=n
  middle : Y.card=22
  right : Z.card=22

def badge (n : ℕ) (v : Seats) : Finset (Finset Pt × ℕ) :=
  {(cap v.1,n),(cap v.2.1,22),(cap v.2.2,22)}

def under (g : Pose) (p : Finset Pt × ℕ) := (p.1.image g.map,p.2)

def Different3 (n : ℕ) (G : List Pose) (v w : Seats) : Prop :=
  ∀ g ∈ G, (badge n v).image (under g) ≠ badge n w

def Free3 (n : ℕ) (G : List Pose) (v : Seats) :=
  ∀ g ∈ G, (badge n v).image (under g)=badge n v → g=identity

instance : Decidable (Different3 n G v w) := by unfold Different3; infer_instance
instance : Decidable (Free3 n G v) := by unfold Free3; infer_instance

theorem Marked.carry (a : Marked n A D v X Y Z) (e : B=A.image g.map) :
    Triad 24 20 B (D.toFinset.image g.map)
      ((cap v.1).image g.map) ((cap v.2.1).image g.map) ((cap v.2.2).image g.map)
      (X.image g.map) (Y.image g.map) (Z.image g.map) := by
  rw [e,← funext g.action]
  exact a.trace.map g.chart

theorem Marked.matching (a : Marked n A D v X Y Z) (b : Marked n B E w I J K)
    (e : B=A.image g.map) :
    E.toFinset=D.toFinset.image g.map ∧ (badge n v).image (under g)=badge n w := by
  have z := a.carry e
  refine ⟨(b.trace.fit z).1,?_⟩
  have l := Subset.antisymm (z.included b.trace) (b.trace.included z)
  have t := congrArg (fun U : Finset (Finset Pt × Finset Pt) =>
    U.image (fun p => (p.1,p.2.card))) l
  have j : Function.Injective g.map := by rw [← funext g.action];exact g.chart.inj
  simp only [bundles,image_insert,image_singleton,card_image_of_injective _ j,
    a.left,a.middle,a.right,b.left,b.middle,b.right] at t
  simpa only [badge,under,image_insert,image_singleton] using t

def ValidSeats (v : Seats) :=
  cap v.1 ≠ cap v.2.1 ∧ cap v.1 ≠ cap v.2.2 ∧ cap v.2.1 ≠ cap v.2.2

instance : Decidable (ValidSeats v) := by unfold ValidSeats;infer_instance

theorem Marked.rigid (a : Marked n A D v X Y Z) (b : Marked n B D v I J K)
    (h : Congruent A B) (r : AllTurns D G) (q : Free3 n G v) (l : ValidSeats v) :
    X=I ∧ Y=J ∧ Z=K := by
  obtain ⟨g,c⟩ := Congruent.pose_iff.mp h
  obtain ⟨e,x⟩ := a.matching b c
  have w : g.map=id := by
    rw [q g (r g e) x]
    exact funext fun u => zero_add u
  have m := a.carry c
  rw [w,image_id,image_id,image_id,image_id,image_id,image_id,image_id] at m
  exact m.same b.trace l.1 l.2.1 l.2.2

end Grow.Saddle.Gauge.Trio
end Hex.Honey
