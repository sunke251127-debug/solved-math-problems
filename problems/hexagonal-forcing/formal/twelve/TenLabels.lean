import CheckedMotions
import BookPartition

/-! The four lattice labels and their motion tests at order ten. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open World PointGroup Census16
open scoped Classical
variable {A B : Finset Pt} {x y : Frame} {u v : Label} {D : World} {i j : D.Area}

def still : Label := (1,true,true,false)

theorem allowed_ten (a : Optimal A 10) (v : HasLabel A u) :
    u=plain ∨ u=rotation ∨ u=reflection ∨ u=still := by
  obtain ⟨r,b,s,e⟩ := u
  have t := (grid_spectrum (k:=10) (r:=r) (b:=b) (s:=s) (e:=e) (by decide)).mp ⟨A,a,v⟩
  cases b <;> cases s <;> cases e <;>
    simp [GridOrders,Detailed,Allowed,PairOrder,IsHalfTurn.FaceOrder,
      plain,rotation,reflection,still] at t ⊢ <;> omega
theorem one_label (a : Optimal A 10) :
    HasLabel A plain ∨ HasLabel A rotation ∨ HasLabel A reflection ∨ HasLabel A still := by
  obtain ⟨r,b,s,e,v⟩ := grid_complete A
  have z : HasLabel A (r,b,s,e) := v
  rcases allowed_ten a z with d|d|d|d
  · exact .inl (d ▸ z)
  · exact .inr (.inl (d ▸ z))
  · exact .inr (.inr (.inl (d ▸ z)))
  exact .inr (.inr (.inr (d ▸ z)))

def signed (b : Bool) : Label := if b then reflection else still

theorem mirror_label {b : Bool} (a : Optimal A 10) :
    HasLabel A (signed b) ↔ AxisSign b A := by
  constructor
  · intro x
    cases b
    · exact x.1.2.mpr rfl
    exact (detail_single.mp x.1).2
  intro v
  rcases one_label a with y|y|y|y
  · exact ((bare_iff.mp y.1.1).2 v.mirror).elim
  · exact (((half_only_iff (by decide) a).mp y.1.1).2 v.mirror).elim
  · have : b=true := one_sign y.1.1 v (detail_single.mp y.1).2
    subst b
    exact y
  have : b=false := one_sign y.1.1 v (y.1.2.mpr rfl)
  subst b
  exact y

theorem turn_label (a : Optimal A 10) : HasLabel A rotation ↔ Twofold A := by
  refine ⟨fun t => ((half_only_iff (by decide) a).mp t.1.1).1, fun t => ?_⟩
  rcases one_label a with y|y|y|y
  · exact ((bare_iff.mp y.1.1).1.1 t).elim
  · exact y
  · exact ((mirror_iff.mp y.1.1).1.1 t).elim
  exact ((mirror_iff.mp y.1.1).1.1 t).elim

theorem plain_label (a : Optimal A 10) :
    HasLabel A plain ↔ ¬Twofold A ∧ ¬ParityMotion true A A := by
  constructor
  · intro y
    have v := bare_iff.mp y.1.1
    exact ⟨v.1.1,v.2⟩
  rintro ⟨t,m⟩
  rcases one_label a with y|y|y|y
  · exact y
  · exact (t ((turn_label a).mp y)).elim
  · exact (m (mirror_iff.mp y.1.1).2).elim
  exact (m (mirror_iff.mp y.1.1).2).elim

end Hex.Honey.Books
