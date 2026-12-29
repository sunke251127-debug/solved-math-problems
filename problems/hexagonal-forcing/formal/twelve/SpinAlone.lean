import MirrorMove
import SpinSpectrum

/-! The common marker (2,12) rules out all three mirror directions in the rotating three-arm construction. The seed of order six has a separate witness. -/
namespace Hex.Honey.ThreeArms
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}
variable {v p q : Pt}
open Grow

theorem Block.branches_with {r : ℕ} (a : Block X v) (b : Branch Y 1 r)
    (m : p ∈ X) (u : p ∈ Y) (h : 1≤n) : ∃ Z, Branch Z n r ∧ p ∈ Z := by
  by_cases e : n=1
  · subst n
    exact ⟨Y,b,u⟩
  obtain ⟨Z,t⟩ := a.branches b (show 1≤n-1 by omega)
  have w := a.attach t
  rw [show n-1+1=n by omega] at w
  exact ⟨_,w,mem_union_left _ m⟩

theorem Centre.unreflected {r : ℕ} (a : Centre A) (b : Branch X n r)
    (e : r≤1) (m : ((2,12):Pt) ∈ X) :
    ¬ParityMotion true (flower A X) (flower A X) := by
  intro h
  have u : turn (flower A X)=flower A X := by
    rw [flower,turn_union,turn_union,turn_union,turn_three,a.rotation]
    ac_rfl
  have t := mirror_from_turn (by omega) (a.flower_optimal e b) u h
  have w : ((-2,14):Pt) ∈ flower A X := by
    rw [← t]
    refine mem_image.mpr ⟨(2,12),mem_union_left _ (mem_union_left _ (mem_union_right _ m)),?_⟩
    decide +kernel
  rcases mem_union.mp w with j|j
  · rcases mem_union.mp j with l|l
    · rcases mem_union.mp l with z|z
      · exact (by decide : ¬((-2:ℤ)+14≤2)) (a.start _ (mem_sdiff.mpr ⟨z,by decide⟩))
      exact (by decide : ¬((-1:ℤ)≤-2)) (b.near _ z).1
    obtain ⟨y,c,d⟩ := mem_image.mp l
    have := b.near _ c
    rw [rotate,Prod.mk.injEq] at d
    omega
  obtain ⟨y,c,d⟩ := mem_image.mp j
  obtain ⟨z,f,rfl⟩ := mem_image.mp c
  have := b.near _ f
  simp only [rotate,Prod.mk.injEq] at d
  omega

theorem chiral_step (n : ℕ) (p : 1≤n) {r : ℕ} (e : r≤1) (b : Branch Y 1 r)
    (m : ((2,12):Pt) ∈ Y) : ∃ A, Optimal A (3+12*n+3*r) ∧
      Threefold A ∧ ¬ParityMotion true A A := by
  obtain ⟨X,z,w⟩ := SpinStep98.step.branches_with b (by decide +kernel : ((2,12):Pt) ∈
    SpinStep98.side.toFinset) m p
  exact ⟨_,SpinHub.origin.flower_optimal e z,SpinHub.origin.rotates _,
    SpinHub.origin.unreflected z e w⟩

theorem chiral_six : ¬ParityMotion true SpinSix.cells.toFinset SpinSix.cells.toFinset := by
  intro h
  have v := mirror_from_turn (by decide) SpinSix.sharp SpinSix.rotation h
  exact (by decide +kernel : reflect SpinSix.cells.toFinset≠SpinSix.cells.toFinset) v

end Hex.Honey.ThreeArms
