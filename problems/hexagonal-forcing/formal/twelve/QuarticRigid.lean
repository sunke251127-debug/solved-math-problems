import QuarticClass
import DirectDouble

/-! Under the two independent moment tests, the complement of the
mirror and half-turn lists is exactly the list of asymmetric figures. -/
namespace Hex.Honey
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {A B : Finset Pt}

theorem Pose.zero_translation {g : Pose} (b : A.Nonempty) (e : A=A.image g.map)
    (t : g.mirror=false) (u : g.turn=0) : ∀ x, g.map x=x := by
  have p (x) : g.map x=g.center+x := by rw [Pose.map,t,u];rfl
  have r : (A.card:ℤ)≠0 := Int.ofNat_ne_zero.mpr (card_pos.mpr b).ne'
  have z (f : Pt →+ ℤ) : f g.center=0 := by
    have a := congrArg (fun s => ∑ x ∈ s, f x) e
    change ∑ x ∈ A, f x = ∑ x ∈ A.image g.map, f x at a
    rw [sum_image g.injective.injOn] at a
    simp only [p,map_add,sum_add_distrib,sum_const,nsmul_eq_mul] at a
    exact (mul_eq_zero.mp (show (A.card:ℤ)*f g.center=0 by omega)).resolve_left r
  have q : g.center=0 := Prod.ext (z (AddMonoidHom.fst ℤ ℤ)) (z (AddMonoidHom.snd ℤ ℤ))
  exact fun x => by rw [p,q,zero_add]

namespace Quartic

theorem Signs.nonempty (v : Signs A) : A.Nonempty := by
  by_contra z
  have b := not_nonempty_iff_eq_empty.mp z
  exact v.nonzero (by simp [moment,b])

theorem Signs.rigidity (v : Signs A) :
    Asymmetric A ↔ ¬ParityMotion true A A ∧ ¬HalfTurn A := by
  constructor
  · refine fun h => ⟨h.no_flip,?_⟩
    rintro ⟨g,m,t,e⟩
    have p := h g e.symm
    have z : g.center=0 := by rw [← g.home_point,g.action,p]
    have q := p (1,0)
    rw [Pose.map,z,m,t,zero_add] at q
    exact (by decide +kernel : Chart.rot 3 (1,0)≠(1,0)) q
  rintro ⟨m,t⟩ g e
  have d : g.mirror=false := Bool.eq_false_iff.mpr fun z => m ⟨g,z,e⟩
  refine Pose.zero_translation v.nonempty e d ?_
  by_contra n
  exact t (v.only_half.mp ⟨g,d,n,e.symm⟩)

theorem Signs.either (v : Signs A) :
    Asymmetric A ∨ (ParityMotion true A A ∧ ¬HalfTurn A) ∨
      (HalfTurn A ∧ ¬ParityMotion true A A) := by
  have x (a : ParityMotion true A A) (b : HalfTurn A) : False :=
    v.exclusive ⟨v.mirror.mpr a,v.half.mpr b⟩
  rw [v.rigidity]
  tauto

end Quartic

namespace Grow.Analysis
open Quartic
variable {S : Stock} {P : Finset Pt → Prop} {n f h : ℕ} {X : List Pt}
variable (p : Analysis P S n f h)
include p

theorem spin_iff (x : X ∈ S) : turnMark X=true ↔ HalfTurn X.toFinset := by
  obtain ⟨_,a,b⟩ := p.sound X x
  rw [turnMark,Quartic.half,decide_eq_true_eq,exact_cubic a,b.half]

theorem disjoint_tests (x : X ∈ S) (m : mirrorMark X=true) (d : turnMark X=true) :
    False := by
  have v := (p.sound _ x).2.2
  exact v.exclusive ⟨v.mirror.mpr ((p.mirror_iff x).mp m),v.half.mpr ((p.spin_iff x).mp d)⟩

theorem asymmetric_count : CountsClasses (fun A => P A ∧ Asymmetric A) (n-f-h) := by
  have eq : (fun A => P A ∧ Asymmetric A)=
      (fun A => P A ∧ (¬ParityMotion true A A ∧ ¬HalfTurn A)) := by
    funext A
    exact propext (and_congr_right fun x => (p.signs x).rigidity)
  rw [eq]
  apply p.filter_count (fun X => !turnMark X && !mirrorMark X)
  · have t : (S.filter (fun X => !mirrorMark X)).filter turnMark = S.filter turnMark := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro x e
      by_cases b : turnMark x=true
      · have y := Bool.eq_false_iff.mpr (fun m => p.disjoint_tests e m b)
        simp [b,y]
      simp [Bool.eq_false_iff.mpr b]
    have y := (List.filter_append_perm mirrorMark S).length_eq
    have z := (List.filter_append_perm turnMark (S.filter fun X => !mirrorMark X)).length_eq
    rw [List.length_append,p.mirrorCount,p.length] at y
    rw [List.length_append,t,p.halfCount,List.filter_filter] at z
    omega
  · intro X e
    rw [← p.mirror_iff e,← p.spin_iff e]
    simp [and_comm]
  exact fun e x => ⟨fun m => x.1 (mirror_move e.symm m),fun d => x.2 (half_move e.symm d)⟩

end Grow.Analysis
end Hex.Honey
