import BookParts
import MirrorMove

/-! Count directed classes by splitting off all shapes with a mirror. -/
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
variable {P Q : Finset Pt → Prop}

theorem direct_union (a : DirectCount P n) (b : DirectCount Q k)
    (s : Stable P) (q : Stable Q) (h : ∀ A, P A → Q A → False) :
    DirectCount (fun A => P A ∨ Q A) (n+k) := by
  obtain ⟨f,m,u⟩ := a
  obtain ⟨g,d,v⟩ := b
  refine DirectCount.from_type (Sum.elim f g) (fun e x => x.imp (s e) (q e)) ?_ ?_ ?_ (by simp)
  · rintro (i|i)
    · exact .inl (m _)
    exact .inr (d _)
  · rintro (i|i) (j|j) t
    · exact congrArg Sum.inl (((u _).mp (m j)).unique t (ParityMotion.refl _))
    · exact (h _ (s t.congruent (m i)) (d j)).elim
    · exact (h _ (m j) (q t.congruent (d i))).elim
    exact congrArg Sum.inr (((v _).mp (d j)).unique t (ParityMotion.refl _))
  rintro A (x|x)
  · obtain ⟨i,w⟩ := ((u A).mp x).exists
    exact ⟨.inl i,w⟩
  obtain ⟨i,w⟩ := ((v A).mp x).exists
  exact ⟨.inr i,w⟩

theorem same_hands (a : CountsClasses P n) (s : Stable P)
    (h : ∀ A, P A → ParityMotion true A A) : DirectCount P n := by
  obtain ⟨f,m,u⟩ := a
  refine DirectCount.from_type f s m (fun _ j t =>
    ((u _).mp (m j)).unique t.congruent (Congruent.refl _)) ?_ (by simp)
  intro A x
  obtain ⟨i,t⟩ := ((u A).mp x).exists
  obtain ⟨g,y⟩ := Congruent.pose_iff.mp t
  have r : ParityMotion g.mirror (f i) A := ⟨g,rfl,y⟩
  cases e : g.mirror with
  | false => rw [e] at r; exact ⟨i,r⟩
  | true =>
    rw [e] at r
    exact ⟨i,r.trans (h A x)⟩

theorem count_hands (m : CountsClasses (fun A => P A ∧ ParityMotion true A A) k)
    (q : CountsClasses (fun A => P A ∧ ¬ParityMotion true A A) n) (s : Stable P) :
    DirectCount P (k+2*n) := by
  have a : Stable (fun A => P A ∧ ParityMotion true A A) :=
    fun e x => ⟨s e x.1,e.take_mirror x.2⟩
  have b : Stable (fun A => P A ∧ ¬ParityMotion true A A) :=
    fun e x => ⟨s e x.1,fun t => x.2 (e.symm.take_mirror t)⟩
  have y := direct_union (same_hands m a (fun _ x => x.2))
    (q.doubled b (fun _ x => x.2)) a b (fun _ z w => w.2 z.2)
  have v : (fun A => (P A ∧ ParityMotion true A A) ∨ (P A ∧ ¬ParityMotion true A A))=P := by
    funext A
    exact propext (by tauto)
  rwa [v] at y

end Saddle
end Grow
end Hex.Honey
