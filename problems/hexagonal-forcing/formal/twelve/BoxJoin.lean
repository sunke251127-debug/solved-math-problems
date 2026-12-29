import BoxOrbit

/-! Four disjoint arm attachments with two possible charging rules. Each reflection or half-turn which exchanges the two colours reverses the inlet label. -/
namespace Hex.Honey.FourArms
open Finset ThreeArms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}
variable {v p q : Pt}
variable {fixed : Bool} {z : ℤ} {d h : ℕ}

def four (z : ℤ) (S : Finset Pt) : List Opening :=
  [(S,true),(left S,false),(half z S,false),(half z (left S),true)]

theorem strip {g : Pose} (a : A.image g.map=A) (u : Apart (A \ S) X) :
    Apart (A \ S.image g.map) (X.image g.map) := by
  have p := mapped_apart (g:=g) u
  rw [image_sdiff _ _ g.injective,a] at p
  exact p

theorem attach_pair {L : List Opening} {b c : Bool}
    (a : Bundle fixed A ((S,b)::(T,c)::L) k h)
    (x : ArmPrice fixed S X b n) (y : ArmPrice fixed T Y c n)
    (l : X.card=d) (m : Y.card=d)
    (u : Apart (A \ S) X) (v : Apart (A \ T) Y) (w : Apart X Y) :
    Bundle fixed (A ∪ (X ∪ Y)) L (k+2*n) (h+2*d) := by
  have r := (a.attach x l u).attach y m (v.lift_sdiff w)
  rw [← union_assoc,show k+2*n=k+n+n by omega,show h+2*d=h+d+d by omega]
  exact r

theorem attach_box (a : Bundle fixed A (four z S) k h) (s : symmetric z A)
    (x : ArmPrice fixed S X true n) (l : X.card=d)
    (u : Apart (A \ S) X) (v : sector z X) :
    Bundle fixed (cross z A X) [] (k+4*n) (h+4*d) := by
  have c : (left X).card=d := (card_image_of_injective _ leftPose.injective).trans l
  have r : ArmPrice fixed (left S) (left X) false n := x.move leftPose
  have g : Apart (A \ left S) (left X) := strip (g:=leftPose) s.1 u
  have p := attach_pair (L:=[(half z S,false),(half z (left S),true)])
    a x r l c u g v.pair
  have f : Apart (both X) (half z X ∪ half z (left X)) := by
    rw [← half_union]; exact v.far
  have y : Apart (both X) (half z X) := (f.symm.sub subset_union_left).symm
  have t : Apart (both X) (half z (left X)) := (f.symm.sub subset_union_right).symm
  have zv : IsHalfTurn (halfPose z) := ⟨rfl,rfl⟩
  have w : ArmPrice fixed (half z S) (half z X) false n := by
    have h := x.move (halfPose z)
    rw [zv.switch] at h
    exact h
  have q : ArmPrice fixed (half z (left S)) (half z (left X)) true n := by
    have h := r.move (halfPose z)
    rw [zv.switch] at h
    exact h
  have c₀ : (half z X).card=d := (card_image_of_injective _ (halfPose z).injective).trans l
  have c₁ : (half z (left X)).card=d := (card_image_of_injective _ (halfPose z).injective).trans c
  have e := attach_pair p w q c₀ c₁
    ((strip (g:=halfPose z) s.2 u).lift_sdiff y)
    ((strip (g:=halfPose z) s.2 g).lift_sdiff t)
    (mapped_apart (g:=halfPose z) v.pair)
  rw [cross,both,half_union,show k+4*n=k+2*n+2*n by omega,show h+4*d=h+2*d+2*d by omega]
  exact e

theorem box_exists (a : Bundle fixed A (four z S) k h) (s : symmetric z A)
    (x : ArmPrice fixed S X true n) (l : X.card=d)
    (u : Apart (A \ S) X) (v : sector z X)
    (e : 1≤k+4*n) (r : h+4*d=H (k+4*n)) :
    ∃ C, Optimal C (k+4*n) ∧ TwoAxes C :=
  ⟨_,(attach_box a s x l u v).close e r,s.whole X⟩

end Hex.Honey.FourArms
