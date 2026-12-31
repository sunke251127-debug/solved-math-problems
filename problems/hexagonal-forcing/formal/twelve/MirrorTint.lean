import MirrorAxis

/-! The reflection must interchange the two vertex colours. The other parity creates a full corner in the core. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

variable {x : Pt}

theorem mirror_axis_colour (t : Triangular g) (d : h.mirror=true)
    (u : g.map x=x) (v : h.map x=x) (m : x ∈ A)
    (l : Meets A) (r : 1<A.card) (s : ∀ y ∈ A, g.map y ∈ A)
    (z : ∀ y ∈ A, h.map y ∈ A) (a : (buried A).card=0) :
    (!tint h.turn)=true := by
  by_contra b
  have near : ∃ i : I, x+dir i ∈ A := by
    by_contra! bad
    have q : A ⊆ ({x} : Finset Pt) := by
      intro y n
      apply mem_singleton.mpr
      refine l (fun w => w=x) ?_ x m rfl y n
      rintro y _ p w ⟨i,rfl⟩ rfl
      exact (bad i w).elim
    have := card_le_card q
    rw [card_singleton] at this
    omega
  obtain ⟨i,p⟩ := near
  have step (j : I) (n : x+dir j ∈ A) : x+dir (g.turn+j) ∈ A := by
    have w := s _ n
    rw [← g.action,← g.chart.move,g.action,u,g.direction,Pose.bearing,t.1] at w
    exact w
  have w := z _ p
  rw [← h.action,← h.chart.move,h.action,v,h.direction,d] at w
  have one : ∀ k v i : I, (k=2 ∨ k=4) → (!tint v)≠true →
      Pose.bearing true v i=i+1 ∨ Pose.bearing true v i=k+i+1 ∨
      Pose.bearing true v i=k+(k+i)+1 := by decide +kernel
  have bad (j : I) (n : x+dir j ∈ A) (q : Pose.bearing true h.turn i=j+1) : False := by
    rw [q] at w
    have e : (buried A).Nonempty :=
      ⟨_,in_buried.mpr ((star_full m j).mpr ⟨n,w⟩)⟩
    exact (Nat.ne_of_gt (card_pos.mpr e)) a
  rcases one _ _ i t.2 b with f|f|f
  · exact bad _ p f
  · exact bad _ (step i p) f
  exact bad _ (step _ (step i p)) f

end Hex.Honey
