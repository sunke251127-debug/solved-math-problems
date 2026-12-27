import Affine

/-! The chart-based equivalence used by the certificates is exactly
translation, a multiple of 60 degrees, and an optional reflection. -/
namespace Hex.Honey
open Finset

theorem all_int (P : ℤ → Prop) (z : P 0) (s : ∀ n, P n ↔ P (n+1)) (n : ℤ) : P n := by
  have up (m : ℕ) : P m := by
    induction m with
    | zero => exact z
    | succ m ih => exact (s _).mp ih
  have down (m : ℕ) : P (- (m:ℤ)) := by
    induction m with
    | zero => simpa using z
    | succ m ih =>
      exact (s _).mpr (by rw [show -((m+1:ℕ):ℤ)+1= -(m:ℤ) by omega];exact ih)
  cases n with
  | ofNat m => exact up m
  | negSucc m => exact down (m+1)

theorem all_grid (P : Pt → Prop) (z : P 0)
    (h : ∀ p, P p ↔ P (p+dir 0)) (v : ∀ p, P p ↔ P (p+dir 1)) (p : Pt) : P p := by
  have a (x y : ℤ) : (x,y)+dir 0=(x+1,y) := Prod.ext rfl (add_zero y)
  have b (x y : ℤ) : (x,y)+dir 1=(x,y+1) := Prod.ext (add_zero x) rfl
  have t : ∀ x : ℤ, P (x,0) :=
    all_int (fun x => P (x,0)) z (fun n => by simpa only [a] using h (n,0))
  exact all_int (fun y => P (p.1,y)) (t _) (fun n => by simpa only [b] using v (p.1,n)) _

namespace Chart
variable {c e : Bool} (F : Chart c) (G : Chart e)

theorem onto : Function.Surjective F.f := by
  let P := fun p => ∃ x, F.f x=p
  have r (i p) : P p ↔ P (p+dir i) := by
    obtain ⟨j,rfl⟩ := F.reach i
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_,(F.move ..).symm⟩
    rintro ⟨u,h⟩
    refine ⟨u-dir j,?_⟩
    apply add_right_cancel (b:=dir (F.d j))
    rw [F.move,sub_add_cancel,h]
  exact all_grid P (by
    obtain ⟨x,h⟩ := (show ∃ x, F.f x=F.f 0 from ⟨_,rfl⟩)
    have go := all_grid (fun u => P (F.f 0+u)) (by change P (F.f 0+0); rw [add_zero];exact ⟨_,h⟩)
      (fun p => by simpa only [add_assoc] using r 0 (F.f 0+p))
      (fun p => by simpa only [add_assoc] using r 1 (F.f 0+p)) (-F.f 0)
    rwa [add_neg_cancel] at go) (r 0) (r 1)

theorem same_map (z : F.f 0=G.f 0) (a : F.d 0=G.d 0) (b : F.d 1=G.d 1) : F.f=G.f := by
  have t {i} (g : F.d i=G.d i) (p) :
      F.f p=G.f p ↔ F.f (p+dir i)=G.f (p+dir i) := by
    rw [← F.move,← G.move,g,add_left_inj]
  exact funext (all_grid (fun p => F.f p=G.f p) z (t a) (t b))

theorem poses : ∃ g : Pose, F.f=g.map := by
  rcases F.angle 0 with ⟨u,v⟩|⟨u,v⟩
  · let g : Pose := ⟨F.f 0,F.a 0,false⟩
    refine ⟨g,(F.same_map g.chart ?_ (by simpa [g,Pose.chart,base] using u) ?_).trans (funext g.action)⟩
    · rw [g.action]
      change F.f 0=F.f 0+rot (F.a 0) 0
      rw [show ∀ i, rot i 0=0 by decide +kernel,add_zero]
    · simpa [g,Pose.chart,base] using v
  · let g : Pose := ⟨F.f 0,F.a 0,true⟩
    refine ⟨g,(F.same_map g.chart ?_ ?_ ?_).trans (funext g.action)⟩
    · rw [g.action]
      change F.f 0=F.f 0+rot (F.a 0) 0
      rw [show ∀ i, rot i 0=0 by decide +kernel,add_zero]
    · simpa [g,Pose.chart,swap,base] using u
    · simpa [g,Pose.chart,swap,base] using v

noncomputable def inverse : Chart c where
  f := Function.invFun F.f
  inj := (Function.rightInverse_invFun F.onto).leftInverse.injective
  d := Function.invFun F.d
  a := Function.invFun F.a
  reach := Function.invFun_surjective (Finite.surjective_iff_bijective.mp F.reach).1
  corners := Function.invFun_surjective (Finite.surjective_iff_bijective.mp F.corners).1
  move p i := by
    apply F.inj
    rw [← F.move,Function.rightInverse_invFun F.onto,Function.rightInverse_invFun F.reach,
        Function.rightInverse_invFun F.onto]
  angle i := by
    have r := F.angle (Function.invFun F.a i)
    rw [Function.rightInverse_invFun F.corners] at r
    have e := Function.leftInverse_invFun (Finite.surjective_iff_bijective.mp F.reach).1
    have w : ∀ x y, F.d x=y → Function.invFun F.d y=x := fun x _ h => h ▸ e x
    exact r.elim (fun g => .inl ⟨w _ _ g.1,w _ _ g.2⟩)
      (fun g => .inr ⟨w _ _ g.2,w _ _ g.1⟩)
  shade i := by
    have f := F.shade (Function.invFun F.a i)
    rw [Function.rightInverse_invFun F.corners] at f
    rw [f]
    cases c <;> cases tint (Function.invFun F.a i) <;> rfl

theorem undo (p : Pt) : F.inverse.f (F.f p)=p := Function.leftInverse_invFun F.inj _
theorem redo (p : Pt) : F.f (F.inverse.f p)=p := Function.rightInverse_invFun F.onto _

end Chart

def Congruent (A B : Finset Pt) : Prop := ∃ c, ∃ F : Chart c, B=A.image F.f
namespace Congruent
variable {A B C : Finset Pt}

theorem pose_iff : Congruent A B ↔ ∃ g : Pose, B=A.image g.map := by
  constructor
  · rintro ⟨_,F,rfl⟩
    obtain ⟨g,e⟩ := F.poses
    exact ⟨g,by rw [e]⟩
  · rintro ⟨g,rfl⟩
    exact ⟨_,g.chart,by rw [funext g.action]⟩

theorem refl (A : Finset Pt) : Congruent A A := by
  refine pose_iff.mpr ⟨⟨0,0,false⟩,?_⟩
  change A=A.image (fun p => (0 : Pt)+p)
  simp

theorem symm (a : Congruent A B) : Congruent B A := by
  obtain ⟨_,F,rfl⟩ := a
  refine ⟨_,F.inverse,?_⟩
  rw [image_image]
  simp [Function.comp_def,F.undo]

theorem trans (a : Congruent A B) (b : Congruent B C) : Congruent A C := by
  obtain ⟨_,F,rfl⟩ := a
  obtain ⟨_,G,rfl⟩ := b
  exact ⟨_,G.comp F,image_image⟩

end Congruent
end Hex.Honey
