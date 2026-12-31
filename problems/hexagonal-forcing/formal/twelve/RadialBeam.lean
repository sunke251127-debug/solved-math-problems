import ArmSector

/-! A separating linear functional certifies every translate in each of two unbounded strips. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial

variable {A B X Y : Finset Pt} {u v f : Pt} {n m : ℕ} {a b : ℤ}
open ThreeArms (rise)

def column (X : Finset Pt) (u : Pt) : ℕ → Finset Pt
  | 0 => ∅
  | n+1 => X ∪ rise u (column X u n)

theorem lift_column (X : Finset Pt) (v : Pt) (n : ℕ) :
    rise v (column X v n)=column (rise v X) v n := by
  induction n with
  | zero => simp [column,rise]
  | succ n ih =>
    rw [column,column,← ih]
    exact image_union _ _

def dot (f p : Pt) : ℤ := f.1*p.1+f.2*p.2

theorem project (f p q : Pt) : dot f (p+q)=dot f p+dot f q := by
  simp only [dot,Prod.fst_add,Prod.snd_add,mul_add]
  omega

theorem behind (h : ∀ p ∈ X, dot f p≤a) (d : dot f u≤0) :
    ∀ p ∈ column X u n, dot f p≤a := by
  induction n with
  | zero => simp [column]
  | succ n ih =>
    intro p m
    rw [column] at m
    rcases mem_union.mp m with i|i
    · exact h _ i
    obtain ⟨y,t,rfl⟩ := mem_image.mp i
    rw [project]
    exact (add_le_add d (ih _ t)).trans (by simp)

theorem beyond (h : ∀ p ∈ Y, b≤dot f p) (d : 0≤dot f v) :
    ∀ p ∈ column Y v m, b≤dot f p := by
  induction m with
  | zero => simp [column]
  | succ m ih =>
    intro p t
    rw [column] at t
    rcases mem_union.mp t with i|i
    · exact h _ i
    obtain ⟨y,q,rfl⟩ := mem_image.mp i
    rw [project]
    exact le_trans (by simp) (add_le_add d (ih _ q))

def Screen (X : Finset Pt) (u : Pt) (Y : Finset Pt) (v : Pt) : Prop :=
  ∃ (f : Pt) (a b r : ℤ), dot f u≤0 ∧ 0≤dot f v ∧ 0≤r ∧
    (∀ i : I, dot f (dir i)≤r) ∧ a+r<b ∧ (∀ p ∈ X, dot f p≤a) ∧ (∀ q ∈ Y, b≤dot f q)

theorem Screen.gap (c : Screen X u Y v) (n m : ℕ) :
    Apart (column X u n) (column Y v m) := by
  obtain ⟨f,a,b,r,l,h,z,w,d,s,t⟩ := c
  intro p i q j e
  have r1 := behind s l p i
  have r2 := beyond t h q j
  rcases e with rfl|⟨o,rfl⟩
  · omega
  rw [project] at r2
  have := w o
  omega

structure Clear (A X : Finset Pt) (u : Pt) : Prop where
  near : Apart A X
  far : Screen A 0 (rise u X) u

theorem Clear.gap (c : Clear A X u) (n : ℕ) : Apart A (column X u n) := by
  cases n with
  | zero => intro p _ q e;simp [column] at e
  | succ n =>
    rw [column,lift_column]
    have t := c.far.gap 1 n
    have e : column A 0 1=A := by simp [column,rise]
    rw [e] at t
    exact c.near.add t

def tipStep (g : Pose) (v : Pt) := Chart.rot g.turn (if g.mirror then (v.2,v.1) else v)

theorem carry (g : Pose) (v p : Pt) : g.map (v+p)=tipStep g v+g.map p := by
  unfold Pose.map tipStep
  have e : (if g.mirror then ((v+p).2,(v+p).1) else v+p) =
      (if g.mirror then (v.2,v.1) else v)+(if g.mirror then (p.2,p.1) else p) := by
    cases g.mirror <;> rfl
  rw [e,Chart.rot_plus,add_left_comm]

theorem carry_column (g : Pose) (n : ℕ) :
    (column X u n).image g.map = column (X.image g.map) (tipStep g u) n := by
  induction n with
  | zero => simp [column]
  | succ n ih =>
    rw [column,column,image_union,← ih]
    congr 1
    rw [rise,rise,image_image,image_image]
    exact congrArg (fun f => (column X u n).image f)
      (funext fun x => carry g u x)

end Radial
end Hex.Honey
