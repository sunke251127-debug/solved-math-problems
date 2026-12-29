import RootFlow

/-! Five rooted directed trees. The two numbers in the code refer to the exceptional area. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k n : ℕ}

inductive Kind12 where
  | star4 | path6 | fork6 | end8 | middle8
deriving DecidableEq, Repr

def Kind12.code : Kind12 → ℕ × ℕ
  | .star4   => (4,4)
  | .path6   => (6,2)
  | .fork6   => (6,3)
  | .end8    => (8,1)
  | .middle8 => (8,2)

theorem Kind12.separates : Function.Injective Kind12.code := by
  intro a b e
  cases a <;> cases b <;> first | rfl | contradiction

def Layout12 (r : D.Area) : Kind12 → Prop
  | .star4 => ∃ a b x y,
      D.hubSet r=∅ ∧ D.sinkSet r={a,b,x,y} ∧ D.downstream r={a,b,x,y}
  | .path6 => ∃ a b x y,
      D.hubSet r={a} ∧ D.sinkSet r={b,x,y} ∧
      D.downstream r={b,x} ∧ D.downstream a={b,y}
  | .fork6 => ∃ a b x y,
      D.hubSet r={a} ∧ D.sinkSet r={b,x,y} ∧
      D.downstream r={b,x} ∧ D.downstream a={r,y}
  | .end8 => ∃ a b x y,
      D.hubSet r={a,b} ∧ D.sinkSet r={x,y} ∧ D.downstream r=∅ ∧
      D.downstream a={x,r} ∧ D.downstream b={x,y}
  | .middle8 => ∃ a b x y,
      D.hubSet r={a,b} ∧ D.sinkSet r={x,y} ∧ D.downstream r=∅ ∧
      D.downstream a={r,x} ∧ D.downstream b={r,y}

structure Tree12 (r : D.Area) (c : Kind12) : Prop where
  gap : D.gap r=1
  rooted : D.Rooted r
  size : Fintype.card D.Area=5
  code : c.code=((D.figures r).q,(D.joint r).card)
  layout : D.Layout12 r c

theorem Tree12.unique {D : World} {i j : D.Area} {p q : Kind12} (a : Optimal D.A 12)
    (x : D.Tree12 i p) (y : D.Tree12 j q) : i=j ∧ p=q := by
  have h := (D.unique_gap (n:=2) a).unique x.gap y.gap
  subst j
  exact ⟨rfl,Kind12.separates (x.code.trans y.code.symm)⟩

theorem second_of_pair {X : Finset D.Area} (a : X.card=2) (m : i ∈ X) :
    ∃ j, i≠j ∧ X={i,j} := by
  have h : (X.erase i).card=1 := by rw [card_erase_of_mem m,a]
  obtain ⟨j,w⟩ := card_eq_one.mp h
  refine ⟨j,?_,?_⟩
  · exact (mem_erase.mp (show j ∈ X.erase i by rw [w];simp)).1.symm
  rw [← w,insert_erase m]

theorem paired_cover {X Y : Finset D.Area} (a : X.card=2) (b : Y.card=2)
    (w : (X ∪ Y).card=3) :
    ∃ x y z, x≠y ∧ x≠z ∧ y≠z ∧ X={x,y} ∧ Y={x,z} ∧ X ∪ Y={x,y,z} := by
  have c := card_union_add_card_inter X Y
  obtain ⟨x,v⟩ := card_eq_one.mp (show (X ∩ Y).card=1 by omega)
  obtain ⟨m,l⟩ := mem_inter.mp (show x ∈ X ∩ Y by rw [v];simp)
  obtain ⟨y,d,p⟩ := D.second_of_pair a m
  obtain ⟨z,e,q⟩ := D.second_of_pair b l
  refine ⟨x,y,z,d,e,?_,p,q,?_⟩
  · intro eq
    subst z
    rw [← p] at q
    rw [q,union_idempotent] at w
    omega
  rw [p,q]
  ext i
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

end Hex.Honey.World
