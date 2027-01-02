import GableSignal

/-! Package the whole compatible grid as one packet of distinct inequivalent drawings. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Gable
open Shores Books
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m k : ℕ} {Z W : Stock}

open Shores.Gable
variable {i j a r : ℕ}

def SetUp (D E : List Pt) (s t : Seat) :=
  E.toFinset.card=6 ∧ (cap s).Nonempty ∧ (cap t).Nonempty ∧ cap s≠cap t ∧
  cap s ⊆ E.toFinset ∧ cap t ⊆ E.toFinset ∧ tint s.2=true ∧ tint t.2=true ∧
  E.toFinset ⊆ D.toFinset

instance : Decidable (SetUp D E s t) := by
  unfold SetUp
  infer_instance

theorem bundle {h : ℕ}
    (c : SupportedPivot D.toFinset E.toFinset true k)
    (p : SetUp D E s t)
    (l₁ : Rack D s Z 4 33 i j L)
    (r₁ : Rack D t W l n d e M)
    (y₁ : D.toFinset.card+33+n=84) (y₂ : n+m=84) (y₃ : l+(4+k)=10)
    (b : Row a m i j d e D.toFinset (cap s) (cap t))
    (v : Charted false L M h 0) (u : Lock 51 m D s t) :
    Detailed (OfTree a) 51 m D Z W ⟨(s,t),layouts false D L M,tally h 0 identity⟩ := by
  refine Lined.listed ⟨l₁.keys,r₁.keys,u,?_⟩ l₁.screen r₁.screen v
  intro x i y j h
  obtain ⟨sz,o,q,w,f,g,ls,rs,_⟩ := p
  have lfit := l₁.board.fit _ i
  have r := r₁.board.fit _ j
  rw [ls] at lfit
  rw [rs] at r
  have ab := apart_of_clear (l₁.board.basic _ i).1 (r₁.board.basic _ j).1 h
  have z : Lane D.toFinset E.toFinset (cap s) (cap t) x.cells.toFinset y.cells.toFinset k 4 l :=
    ⟨c,lfit,r,f,g,l₁.board.far i,r₁.board.far j,ab⟩
  obtain ⟨op,tri,x₁,y⟩ := z.certify sz o q (l₁.seated _ i) (r₁.seated _ j)
    (by rw [l₁.board.len i,r₁.board.len j,y₁]) y₃
  rw [List.toFinset_append,List.toFinset_append]
  exact data z op tri x₁ y (l₁.board.len i) (by rw [r₁.board.len j,y₂]) w b
    (l₁.keep _ i) (r₁.keep _ j)

end Grow.Saddle.Gauge.Gable
end Hex.Honey
