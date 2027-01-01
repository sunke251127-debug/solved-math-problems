import TwigLocal

/-! Separate an entire ray from arbitrarily many parallel side rays. A single form controls both translation directions of the latter. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}
open Twig
variable {Z : Finset Pt} {a b c p₀ : ℕ} {v w : Pt} {r : Pose}

def Shield (X : Finset Pt) (v : Pt) (Y : Finset Pt) (w : Pt) :=
  ∃ (f : Pt) (a b r : ℤ), dot f v≤0 ∧ 0≤dot f w ∧ 0≤dot f pitch ∧
    0≤r ∧ (∀ i : I, dot f (dir i)≤r) ∧ a+r<b ∧ (∀ p ∈ X, dot f p≤a) ∧
    ∀ p ∈ ThreeArms.rise pitch Y, b≤dot f p

theorem shifted_column (Y : Finset Pt) (v w : Pt) (m : ℕ) :
    ThreeArms.rise v (column Y w m)=column (ThreeArms.rise v Y) w m := by
  induction m with
  | zero => simp [column,ThreeArms.rise]
  | succ m ih =>
    rw [column,column,← ih]
    simp only [ThreeArms.rise,image_union,image_image]
    congr 1
    exact congrArg (fun f => (column Y w m).image f)
      (funext fun p => add_left_comm v w p)

theorem Shield.gap (h : Shield X v Y w) (k n m : ℕ) :
    Apart (column X v k)
      (ThreeArms.rise pitch (column (column Y w n) pitch m)) := by
  rw [shifted_column,shifted_column]
  obtain ⟨f,a,b,r,l,u,d,y,e,t,q,s⟩ := h
  exact Screen.gap (show Screen X v (column (ThreeArms.rise pitch Y) w n) pitch from
    ⟨f,a,b,r,l,d,y,e,t,q,beyond s u⟩) k m

theorem Shield.flat (h : Shield X v Y 0) (k m : ℕ) :
    Apart (column X v k) (ThreeArms.rise pitch (column Y pitch m)) := by
  have s := h.gap k 1 m
  rw [show column Y 0 1=Y by simp [column,ThreeArms.rise]] at s
  exact s

theorem column_union (A B : Finset Pt) (v : Pt) (m : ℕ) :
    column (A ∪ B) v m=column A v m ∪ column B v m := by
  induction m with
  | zero => simp [column]
  | succ n ih =>
    rw [column,column,column,ih]
    simp only [ThreeArms.rise,image_union]
    ac_rfl

end Radial
end Hex.Honey
