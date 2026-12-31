import GableRack

/-! The five tests on the central patch, expressed only in terms of readings retained by the two attached menus. -/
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

def Row (a m i j d e : ℕ) (A S T : Finset Pt) :=
  (a=13 ∧ m=59 ∧ i=2 ∧ j=7 ∧ d=2 ∧ e=6 ∧ Yield A (A \ (S ∪ T)) 2 5) ∨
  (a=20 ∧ m=42 ∧ d=33 ∧ e=1) ∨
  ((a=27 ∧ m=42 ∨ a=29 ∧ m=59) ∧ i=24 ∧ j=1 ∧ d=24 ∧ e=1) ∨
  (a=32 ∧ m=51)

theorem data {F : Finset Pt} (a : Lane A F S T X Y k n l)
    (o : Optimal (A ∪ X ∪ Y) 10) (tr : HasTriple (A ∪ X ∪ Y))
    (s : Wing (A ∪ X ∪ Y) S X) (t : Wing (A ∪ X ∪ Y) T Y)
    (v : X.card=33) (u : Y.card+m=84) (h : S≠T)
    (b : Row r m i j d e A S T) (x : Yield (S ∪ X) X i j) (y : Yield (T ∪ Y) Y d e) :
    OfTree r (A ∪ X ∪ Y) ∧ Dual 51 m (A ∪ X ∪ Y) A S T X Y := by
  let B := A ∪ X ∪ Y
  have card : (A ∪ X ∪ Y).card=84 := o.2.2.2.trans (by rw [formula];decide)
  obtain ⟨b₁,b₂,b₃,p₂₀,p₂₇,p₁₃,p₂₉,p₃₂⟩ := group10 o tr
  have f := s.here (d:=51) (by rw [card_sdiff_of_subset s.sub,card,v])
  have g := t.here (d:=m) (by rw [card_sdiff_of_subset t.sub,card];omega)
  have w := card_pos.mpr ⟨_,f⟩
  have z := card_pos.mpr ⟨_,g⟩
  have loc := build s t a.free a.rev.free h (d:=51) (e:=m)
    (by rw [card,v]) (by rw [card,u])
  have left := a.within.trans a.base.sub
  have right := a.inside.trans a.base.sub
  rcases b with ⟨rfl,rfl,rfl,rfl,rfl,rfl,b⟩|⟨rfl,rfl,rfl,rfl⟩|⟨b,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨p₁₃.mp ⟨w,z,aggregate b x y left right a.clearX a.clearY a.apart (by decide)⟩,
      loc ((card_union_le _ _).trans b₂)⟩
  · have l := y.limb right a.clearY a.apart.symm
    rw [union_right_comm] at l
    exact ⟨p₂₀.mp ⟨w,z,l.count⟩,loc ((card_union_le _ _).trans b₁)⟩
  · have l := y.limb right a.clearY a.apart.symm
    rw [union_right_comm] at l
    have c := ((x.limb left a.clearX a.apart).sum l a.apart.disj (by decide)).count
    rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨p₂₇.mp ⟨w,z,c⟩,loc ((card_union_le _ _).trans b₁)⟩
    exact ⟨p₂₉.mp ⟨w,z,c⟩,loc ((card_union_le _ _).trans b₂)⟩
  have different : B \ X≠B \ Y := fun e => h (s.same t e).1
  have eq := loc (by rw [two,union_idempotent];exact b₃)
  have q := eq.found
  rw [two,union_idempotent] at q
  refine ⟨p₃₂.mp ?_,eq⟩
  rw [q,card_insert_of_notMem (by simpa only [mem_singleton] using different),card_singleton]

end Grow.Saddle.Gauge.Gable
end Hex.Honey
