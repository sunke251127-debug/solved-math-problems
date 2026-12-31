import Semantic
import WorldGuard
import Arrange

/-! Matching invariance at the level of the actual vertex sets.
The bijections are the identity on each underlying set. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 75000
variable (D E : World)

noncomputable def blockEquiv (e : D.A=E.A) : D.Block ≃ E.Block where
  toFun b := ⟨b.val,by rw [← D.blocks_same E e];exact b.property⟩
  invFun b := ⟨b.val,by rw [D.blocks_same E e];exact b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem block_fixed (e : D.A=E.A) (x : D.Block) : (D.blockEquiv E e x).val=x.val := rfl

theorem lab_equiv (e : D.A=E.A) {u : V} (a : u ∈ D.U) :
    D.blockEquiv E e (D.lab u)=E.lab u := Subtype.ext (D.label_same E e a)

theorem intrinsic_order (e : D.A=E.A) (x y : D.Block) :
    E.le (D.blockEquiv E e x) (D.blockEquiv E e y) ↔ D.le x y := by
  have m (i : D.Block) : D.rep i ∈ E.U := by
    rw [← show D.U=E.U from congrArg verts e]
    exact D.rep_active i
  have p (i : D.Block) : E.lab (D.rep i)=D.blockEquiv E e i := by
    rw [← D.lab_equiv E e (D.rep_active i),D.rep_lab]
  rw [← p,← p,E.by_lab (m _) (m _),← D.reach_same E e (D.rep_active x) (D.rep_active y)]
  rfl

theorem minimal_transfer {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (g : α ≃ β) (h : ∀ x y, s (g x) (g y) ↔ r x y) (b : α) :
    First s (g b) ↔ First r b := by
  constructor
  · intro t x p
    exact g.injective (t _ ((h x b).mpr p))
  intro t y
  obtain ⟨x,rfl⟩ := g.surjective y
  exact fun p => congrArg g (t x ((h x b).mp p))

theorem first_equiv (e : D.A=E.A) (b : D.Block) :
    First E.le (D.blockEquiv E e b) ↔ First D.le b :=
  minimal_transfer _ (D.intrinsic_order E e) b

theorem last_equiv (e : D.A=E.A) (b : D.Block) :
    First (Rev E.le) (D.blockEquiv E e b) ↔ First (Rev D.le) b :=
  minimal_transfer _ (fun x y => D.intrinsic_order E e y x) b

theorem tops_equiv (e : D.A=E.A) (b : D.Block) :
    D.blockEquiv E e b ∈ E.tops ↔ b ∈ D.tops := by
  rw [E.inTops,D.inTops,Ends,Ends,D.first_equiv E e,D.last_equiv E e]

theorem intrinsic_hue (e : D.A=E.A) (b : D.Block) :
    E.hue (D.blockEquiv E e b)=D.hue b :=
  Bool.eq_iff_iff.mpr (by rw [E.hue_true,D.hue_true,D.first_equiv E e])


end Hex.Honey.World
