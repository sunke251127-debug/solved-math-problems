import SaddleFlip
import MirrorAxis

/-! For each of the twelve linear parts the centroid allows at most one translation. The exhaustive list can be certified on the small tile alone. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}


def candidate (A : Finset Pt) (i : I) (b : Bool) : Pose :=
  let q := baryVector A 0
  let v := (Pose.linearPart ⟨0,i,b⟩) q - q
  ⟨(v.1/(A.card:ℤ),v.2/(A.card:ℤ)),i,b⟩

theorem definite (d : 0<A.card) (f : A=A.image g.map) :
    candidate A g.turn g.mirror=g := by
  have b := g.bary A 0
  rw [← f,← g.action,g.home_point] at b
  have r : (Pose.linearPart ⟨0,g.turn,g.mirror⟩) (baryVector A 0)=
      g.linearPart (baryVector A 0) := by
    let x := baryVector A 0
    change (Pose.map ⟨0,g.turn,g.mirror⟩ x-Pose.map ⟨0,g.turn,g.mirror⟩ 0)=g.map x-g.map 0
    simp [Pose.map]
  have y : g.linearPart (baryVector A 0)-baryVector A 0=A.card • g.center := by
    rw [← b,baryVector,baryVector,smul_zero,sub_sub_sub_cancel_right,sub_zero]
  have l (z : ℤ) : (A.card • z)/(A.card:ℤ)=z := by
    rw [nsmul_eq_mul,Int.mul_ediv_cancel_left _ (by omega : (A.card:ℤ)≠0)]
  unfold candidate
  dsimp only
  rw [r,y]
  change (⟨((A.card • g.center.1)/(A.card:ℤ),(A.card • g.center.2)/(A.card:ℤ)),
    g.turn,g.mirror⟩ : Pose)=g
  rw [l,l]

def AllTurns (D : List Pt) (G : List Pose) :=
  ∀ g : Pose, D.toFinset=D.toFinset.image g.map → g ∈ G

def Survey (D : List Pt) (G : List Pose) :=
  ∀ i : I, ∀ b : Bool, let g := candidate D.toFinset i b; same (D.map g.map) D=true → g ∈ G

theorem all_turns {G : List Pose} (n : 0<D.toFinset.card) (w : Survey D G) :
    AllTurns D G := by
  intro g f
  have m := w g.turn g.mirror
  dsimp only at m
  rw [definite n f] at m
  exact m (same_iff.mpr (by rw [map_list];exact f.symm))

instance (S T : Finset Pt) : Decidable (Touching S T) := by
  unfold Touching
  infer_instance

instance (g : Pose) (s t u v : Seat) : Decidable (Pairs g s t u v) := by
  unfold Pairs
  infer_instance

def identity : Pose := ⟨0,0,false⟩

def MatchTest (G : List Pose) (s t : Seat) (b : Bool) (h : Pose) :=
  ∀ g ∈ G, Pairs g s t s t → g=identity ∨ (b=true ∧ g=h)

theorem UniqueTurns.of_test {G : List Pose} (m : AllTurns D G) (e : MatchTest G s t b h) :
    UniqueTurns D s t b h := by
  intro g w p
  refine (e g (m g w) p).imp_left ?_
  rintro rfl
  exact funext fun x => zero_add x

end Saddle
end Grow
end Hex.Honey
