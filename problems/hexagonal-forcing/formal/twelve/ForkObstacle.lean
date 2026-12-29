import TrineMotionRule
import TrineRetract

/-! The union of six-cell terminal rooms is intrinsic. Once its image is known, a single moved cell can obstruct a symmetry for an entire one-ended family. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

open Grow Frontier
variable {R L : List Pt} {o p : Pt}

def target (p q : Pt) (j : I) (b : Bool) : Pose :=
  ⟨q-Chart.rot j (if b then (p.2,p.1) else p),j,b⟩

theorem mapped (g : Pose) (p : Pt) : g=target p (g.map p) g.turn g.mirror := by
  cases g
  simp [target,Pose.map]

def BorderTest (R L : List Pt) (o p : Pt) :=
  p ∈ R ∧ ∀ y ∈ R, ∀ j : I, ∀ b : Bool, (b=true ∨ (!tint j)=true) →
    (∀ z ∈ R, (target p y j b).map z ∈ R) →
    ∃ u ∈ L, ((target p y j b).map u).1 ≤ o.1 ∧ (target p y j b).map u ∉ L

def Traced (D : World) (R : List Pt) :=
  ∀ u, u ∈ R ↔ ∃ t ∈ D.forks 3, u ∈ D.room t.val

theorem stable {u : Pt} (d : Traced D R) (a : u ∈ R) (w : D.Wheel) :
    w.g.map u ∈ R := by
  obtain ⟨t,b,c⟩ := (d u).mp a
  refine (d _).mpr ⟨w.gateMap t,w.keeps_triple b,?_⟩
  rw [w.room,funext w.g.action]
  exact mem_image_of_mem _ c

theorem border_rigid (hk : 1≤k) (a : Optimal D.A k) (t : HasTriple D.A)
    (d : Traced D R) (test : BorderTest R L o p)
    (sub : ∀ u ∈ L, u ∈ D.A) (endAt : ∀ u ∈ D.A, u.1≤o.1 → u ∈ L) :
    Asymmetric D.A := by
  by_contra b
  obtain ⟨_,_,m⟩ := has_motion hk a t b
  obtain ⟨w,f,_,_⟩ := exists_wheel (D:=D) m
  have y := test.2 _ (stable d test.1 w) _ _ f
  rw [← mapped w.g p] at y
  obtain ⟨u,v,e,l⟩ := y (fun _ z => stable d z w)
  have c := w.keep
  rw [funext w.g.action] at c
  exact l (endAt _ (c.symm ▸ mem_image_of_mem _ (sub _ v)) e)

end Ternary

end Hex.Honey
