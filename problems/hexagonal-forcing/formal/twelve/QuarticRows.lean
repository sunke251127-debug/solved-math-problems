import Quartic

/-! Compute the fourth moment after a join. The coordinates of a branch
are read only once, even if it occurs in many placements. -/
namespace Hex.Honey.Quartic
open Finset Angular
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Raw where
  n : ℤ
  a : Pt
  b : Pt
  c : Pt
  d : Pt

def one (p : Pt) : Raw := ⟨1,p,sq p,cube p,fourth p⟩

def zero : Raw := ⟨0,0,0,0,0⟩

def merge (x y : Raw) : Raw :=
  ⟨x.n+y.n,x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩

def read : List Pt → Raw
  | [] => zero
  | p::t => merge (one p) (read t)

theorem read_append (X Y : List Pt) : read (X++Y)=merge (read X) (read Y) := by
  induction X with
  | nil => simp [read,merge,zero]
  | cons p X h => simp [read,h,merge,add_assoc]

theorem read_info (X : List Pt) : (read X).n=X.length ∧ (read X).a=X.sum := by
  induction X with
  | nil => simp [read,zero]
  | cons p X h => simp [read,merge,one,h,Nat.cast_succ,add_comm]

def times (k : ℤ) (v : Pt) : Pt := (k*v.1,k*v.2)

def evaluate (k : ℤ) (w : Pt) (r : Raw) : Pt :=
  times (k*k*k*k) r.d - times (4*k*k*k) (mul w r.c) +
    times (6*k*k) (mul (sq w) r.b) - times (4*k) (mul (cube w) r.a) +
    times r.n (fourth w)

theorem eval_add (k : ℤ) (w : Pt) (x y : Raw) :
    evaluate k w (merge x y)=evaluate k w x+evaluate k w y := by
  apply Prod.ext <;> simp [evaluate,times,merge,mul] <;> ring

theorem eval_one (k : ℤ) (w p : Pt) :
    evaluate k w (one p)=fourth (times k p-w) := by
  apply Prod.ext <;> simp [evaluate,times,one,mul,fourth,cube,sq] <;> ring

theorem eval_list (k : ℤ) (w : Pt) (X : List Pt) :
    evaluate k w (read X)=(X.map fun p => fourth (times k p-w)).sum := by
  induction X with
  | nil => simp [read,evaluate,zero,mul,times,Prod.ext_iff]
  | cons p X h => rw [read,eval_add,eval_one,h,List.map_cons,List.sum_cons]

def value (r : Raw) := evaluate r.n r.a r

theorem exact_moment {X : List Pt} (h : X.Nodup) : value (read X)=moment X.toFinset := by
  have g : ∑ q ∈ X.toFinset, q=X.sum := by
    rw [List.sum_toFinset _ h]
    simp
  have s (p : Pt) : baryVector X.toFinset p=times X.length p-X.sum := by
    rw [baryVector,List.toFinset_card_of_nodup h,g]
    ext <;> simp [times]
  rw [value,eval_list,(read_info X).1,(read_info X).2,moment,List.sum_toFinset _ h]
  simp only [s]

def label (r : Raw) : ℤ := ((light (value r)).toNat % 2147483618 : ℕ)

theorem equal_label {X Y : List Pt} (m : X.Nodup) (n : Y.Nodup)
    (w : Congruent X.toFinset Y.toFinset) : label (read X)=label (read Y) := by
  rw [label,label,exact_moment m,exact_moment n,w.fourth]

end Hex.Honey.Quartic
