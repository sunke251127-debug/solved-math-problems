import TurnCarrier
import SmallResult

/-! All four minimal 22-cell shapes have a nonidentity rotation. This rules out both a single mirror and the trivial group in order three. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

open Grow

theorem order_three_turns (a : Optimal A 3) : Twofold A ∨ Threefold A := by
  obtain ⟨i,t,_⟩ := (catalogue3.2.2 _).mp a
  have p {X} (e : Congruent X A) (v : Pt)
      (k : X=X.image (Pose.mk v 3 false).map) : Twofold A ∨ Threefold A :=
    .inl (e.take_half ⟨⟨v,3,false⟩,⟨rfl,rfl⟩,k⟩)
  rcases (by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i with rfl|rfl|rfl|rfl
  · exact p t (11,8) (by decide +kernel)
  · exact p t (9,11) (by decide +kernel)
  · exact p t (9,11) (by decide +kernel)
  exact .inr (t.take_third ⟨⟨(15,0),2,false⟩,⟨rfl,.inl rfl⟩,by decide +kernel⟩)

theorem Unturned.min_order (p : Unturned A) (hk : 3≤k) (a : Optimal A k) : 4≤k := by
  by_contra h
  have e : k=3 := by omega
  subst k
  exact (order_three_turns a).elim p.1 p.2

end Hex.Honey
