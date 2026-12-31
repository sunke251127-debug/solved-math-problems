import BudPair

/-! When the two branches have unequal orders, every congruence preserves their order. Swapping the two ports is then inadmissible even on a symmetric central tile. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

structure Directed (n m : ℕ) (A : Finset Pt) (D : List Pt) (s t : Seat) (X Y : Finset Pt) : Prop where
  witness : Seal (2+n) (2+m) A D s t X Y
  start : X.card=n
  finish : Y.card=m
  diff : n≠m

def Align (g : Pose) (s t u v : Seat) :=
  Touching ((cap s).image g.map) (cap u) ∧ Touching ((cap t).image g.map) (cap v)

instance (g : Pose) (s t u v : Seat) : Decidable (Align g s t u v) := by
  unfold Align
  infer_instance

theorem Directed.rigid (a : Directed n m A D s t X Y) (w : Directed n m B E u v U V)
    (f : B=A.image g.map) : E.toFinset=D.toFinset.image g.map ∧ Align g s t u v := by
  have h := carry a.witness f
  refine ⟨w.witness.center h,?_⟩
  rcases h.matching w.witness with i|i
  · have l {I J : Finset Pt} (p : I.Nonempty) (eq : I=J) : Touching I J := by
      obtain ⟨x,b⟩ := p
      exact ⟨x,b,eq ▸ b⟩
    exact ⟨l h.one i.1,l h.other i.2.1⟩
  have z := congrArg Finset.card i.2.2.1
  rw [card_image_of_injective _ g.injective,a.start,w.finish] at z
  exact False.elim (a.diff z)

def FixedOrder (D : List Pt) (s t : Seat) :=
  ∀ g : Pose, D.toFinset=D.toFinset.image g.map → Align g s t s t → g.map=id

theorem FixedOrder.check {G : List Pose} (m : AllTurns D G)
    (c : ∀ g ∈ G, Align g s t s t → g=identity) : FixedOrder D s t := by
  intro g w p
  obtain rfl := c g (m g w) p
  exact funext fun x => zero_add x

def Different (G : List Pose) (a b : Seat × Seat) :=
  ∀ g ∈ G, ¬ Align g a.1 a.2 b.1 b.2

theorem Directed.fixed (a : Directed n m A D s t X Y) (w : Directed n m B D s t U V)
    (u : FixedOrder D s t) (f : B=A.image g.map) : g.map=id := by
  obtain ⟨i,p⟩ := a.rigid w f
  exact u g i p

end Grow.Saddle.Gauge

end Hex.Honey
