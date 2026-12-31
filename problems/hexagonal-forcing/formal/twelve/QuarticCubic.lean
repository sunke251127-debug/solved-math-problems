import QuarticRows

/-! An auxiliary third moment rules out the remaining half-turn
when the fourth moment is nonzero. -/
namespace Hex.Honey.Quartic
open Finset Angular
set_option autoImplicit false
set_option maxHeartbeats 1200000

def eval3 (k : ℤ) (w : Pt) (r : Raw) : Pt :=
  times (k*k*k) r.c - times (3*k*k) (mul w r.b) +
    times (3*k) (mul (sq w) r.a) - times r.n (cube w)

theorem eval3_add (k : ℤ) (w : Pt) (x y : Raw) :
    eval3 k w (merge x y)=eval3 k w x+eval3 k w y := by
  apply Prod.ext <;> simp [eval3,times,merge,mul] <;> ring

theorem eval3_one (k : ℤ) (w p : Pt) :
    eval3 k w (one p)=cube (times k p-w) := by
  apply Prod.ext <;> simp [eval3,times,one,mul,cube,sq] <;> ring

theorem eval3_list (k : ℤ) (w : Pt) (X : List Pt) :
    eval3 k w (read X)=(X.map fun p => cube (times k p-w)).sum := by
  induction X with
  | nil => simp [read,eval3,zero,mul,times]
  | cons p X h => rw [read,eval3_add,eval3_one,h,List.map_cons,List.sum_cons]

def value3 (r : Raw) := eval3 r.n r.a r
def moment3 (A : Finset Pt) := ∑ p ∈ A, cube (baryVector A p)

theorem exact_cubic {X : List Pt} (h : X.Nodup) : value3 (read X)=moment3 X.toFinset := by
  have g : ∑ q ∈ X.toFinset, q=X.sum := by
    rw [List.sum_toFinset _ h]
    simp
  have s (p : Pt) : baryVector X.toFinset p=times X.length p-X.sum := by
    rw [baryVector,List.toFinset_card_of_nodup h,g]
    ext <;> simp [times]
  rw [value3,eval3_list,(read_info X).1,(read_info X).2,moment3,List.sum_toFinset _ h]
  simp only [s]

theorem obstructs_half {A : Finset Pt} {g : Pose} (fix : A.image g.map=A)
    (m : g.mirror=false) (h : g.turn=3) : moment3 A=0 := by
  have t (p : Pt) : cube (g.linearPart p)= -cube p := by
    change cube (g.map p-g.map 0)=_
    apply Prod.ext <;> simp [Pose.map,h,m,Chart.rot,cube] <;> ring
  have f : moment3 A= -moment3 A := by
    conv => lhs; rw [← fix,moment3,sum_image g.injective.injOn]
    simp only [Pose.bary,t,sum_neg_distrib,moment3]
  have x := congrArg Prod.fst f
  have y := congrArg Prod.snd f
  simp only [Prod.fst_neg,Prod.snd_neg] at x y
  ext <;> simp <;> omega

end Hex.Honey.Quartic
