import ReefList

/-! Check even congruent 27-cell centres by transporting their two distinguished sockets together. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Reef
open Shores Books
variable {A B S T X Y : Finset Pt} {D E : List Pt} {s t : Seat}
  {L M : List Panel} {x y : Panel} {P Q Z : Stock} {a m n i j u v : ℕ}
variable {g : Pose}

def switchPose (A B : Finset Pt) (i : I) (b : Bool) : Pose :=
  let q := baryVector A 0
  let v := (Pose.linearPart ⟨0,i,b⟩) q - baryVector B 0
  ⟨(v.1/(A.card:ℤ),v.2/(A.card:ℤ)),i,b⟩

theorem fixedBetween (d : 0<A.card) (f : B=A.image g.map) :
    switchPose A B g.turn g.mirror=g := by
  have b := g.bary A 0
  rw [← f,← g.action,g.home_point] at b
  have r : (Pose.linearPart ⟨0,g.turn,g.mirror⟩) (baryVector A 0)=
      g.linearPart (baryVector A 0) := by
    let x := baryVector A 0
    change (Pose.map ⟨0,g.turn,g.mirror⟩ x-Pose.map ⟨0,g.turn,g.mirror⟩ 0)=g.map x-g.map 0
    simp [Pose.map]
  have y : g.linearPart (baryVector A 0)-baryVector B 0=A.card • g.center := by
    rw [← b,baryVector,baryVector,smul_zero,sub_sub_sub_cancel_right,sub_zero]
    rw [show B.card=A.card by rw [f,card_image_of_injective _ g.injective]]
  have l (z : ℤ) : (A.card • z)/(A.card:ℤ)=z := by
    rw [nsmul_eq_mul,Int.mul_ediv_cancel_left _ (by omega : (A.card:ℤ)≠0)]
  unfold switchPose
  dsimp only
  rw [r,y]
  change (⟨((A.card • g.center.1)/(A.card:ℤ),(A.card • g.center.2)/(A.card:ℤ)),
    g.turn,g.mirror⟩ : Pose)=g
  rw [l,l]


def tests (D E : List Pt) (F N : List Part) :=
  ∀ i : I, ∀ b : Bool, let g := switchPose D.toFinset E.toFinset i b;
    same (D.map g.map) E=true → ∀ s ∈ F.map Part.seats, ∀ t ∈ N.map Part.seats,
      ¬ Align g s.1 s.2 t.1 t.2

def separate (p q : Page) : Prop := ∀ C ∈ p.stock, ∀ K ∈ q.stock, Distinct C K

theorem cross {R : Finset Pt → Prop} {F N : List Part}
    (p : ∀ x ∈ F, Swift.Detailed R n m D P Q x)
    (q : ∀ x ∈ N, Swift.Detailed R n m E P Q x)
    (d : 0<D.toFinset.card) (t : tests D E F N) : separate (page D F) (page E N) := by
  intro C l K r c
  change C ∈ F.flatMap Part.stock at l
  change K ∈ N.flatMap Part.stock at r
  obtain ⟨x,e,f⟩ := List.mem_flatMap.mp l
  obtain ⟨y,a,b⟩ := List.mem_flatMap.mp r
  obtain ⟨g,h⟩ := Congruent.pose_iff.mp c
  obtain ⟨_,_,u⟩ := (p x e).marks C f
  obtain ⟨_,_,v⟩ := (q y a).marks K b
  obtain ⟨eq,z,_⟩ := Swift.preserved u v h
  have j := t g.turn g.mirror
  dsimp only at j
  rw [fixedBetween d eq] at j
  exact j (same_iff.mpr (by rw [map_list];exact eq.symm))
    x.seats (List.mem_map.mpr ⟨x,e,rfl⟩) y.seats (List.mem_map.mpr ⟨y,a,rfl⟩) z

end Grow.Saddle.Gauge.Reef
end Hex.Honey
