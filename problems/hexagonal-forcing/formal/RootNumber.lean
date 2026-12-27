import TouchVertices
import CellQuestions

/-! Count all root translations, even when a shape has a symmetry.
A finite, nonempty set admits no nonzero translation period. -/
namespace Hex.Honey.Grow
open Finset
open scoped Classical
variable {A : Finset Pt} {p q : Pt} {k n : ℕ}

def rooted (A : Finset Pt) (p : Pt) := A.image (· - p)

theorem move_root (A : Finset Pt) (p : Pt) : Congruent A (rooted A p) := by
  apply Congruent.pose_iff.mpr
  refine ⟨⟨-p,0,false⟩,?_⟩
  change A.image (· - p)=A.image (fun x => -p+x)
  simp [sub_eq_add_neg,add_comm]

theorem same_root (u : A.Nonempty) : Function.Injective (rooted A) := by
  intro p q e
  have h := congrArg (fun Y : Finset Pt => ∑ x ∈ Y, x) e
  have r (p : Pt) : (∑ x ∈ rooted A p, x) = (∑ x ∈ A, x) - A.card • p := by
    have j : Function.Injective (fun x : Pt => x-p) := fun _ _ g => sub_left_inj.mp g
    rw [rooted,sum_image j.injOn,sum_sub_distrib,sum_const]
  change (∑ x ∈ rooted A p, x) = ∑ x ∈ rooted A q, x at h
  rw [r,r,sub_right_inj] at h
  have z : (A.card:ℤ) ≠ 0 := by have := card_pos.mpr u;omega
  apply Prod.ext
  · have t := congrArg Prod.fst h
    change A.card • p.1=A.card • q.1 at t
    rw [nsmul_eq_mul,nsmul_eq_mul] at t
    exact mul_left_cancel₀ z t
  have t := congrArg Prod.snd h
  change A.card • p.2=A.card • q.2 at t
  rw [nsmul_eq_mul,nsmul_eq_mul] at t
  exact mul_left_cancel₀ z t

noncomputable def budget (k : ℕ) := if k ≤ 1 then 3*H k+3 else min (3*H k+3) (5*H k+13-20*k)

theorem limits (a : Optimal A k) :
    (coat A ∅).card+(H k-1) ≤ budget k := by
  obtain ⟨b,c,e,h⟩ := a
  have u := card_pos.mpr b.1
  have v := flat_iff_holeFree.mpr b
  have t := v.charge_bound (disjoint_empty_right A)
  have p := v.shell
  unfold budget
  split
  · omega
  have := fringe_bound b c (by omega)
  omega

theorem AtLeast.upper (a : AtLeast k n) :
    n * H k ≤ (budget k).choose (H k-1) := by
  obtain ⟨f,x,y⟩ := a
  let U := fun i => (f i).image (rooted (f i))
  have u (i) : (U i).card=H k :=
    (card_image_of_injective _ (same_root (x i).1.1)).trans (x i).2.2.2
  have sep : Set.PairwiseDisjoint (↑(univ : Finset (Fin n))) U := by
    intro i _ j _ d
    apply disjoint_left.mpr
    intro W h m
    obtain ⟨p,_,hp⟩ := mem_image.mp h
    obtain ⟨q,_,hq⟩ := mem_image.mp m
    apply d
    apply y
    have g := move_root (f i) p
    rw [hp,← hq] at g
    exact g.trans (move_root _ _).symm
  let S := univ.biUnion U
  have nS : S.card=n*H k := by
    rw [show S=univ.biUnion U from rfl,card_biUnion sep]
    simp [u]
  rw [← nS]
  apply interview S (singleton_nonempty (0:Pt)) ∅
  intro W h
  obtain ⟨i,_,m⟩ := mem_biUnion.mp h
  obtain ⟨p,t,rfl⟩ := mem_image.mp m
  have o := (move_root (f i) p).convey (x i)
  have d : (0:Pt) ∈ rooted (f i) p := mem_image.mpr ⟨p,t,sub_self p⟩
  have z := o.2.2.2
  have a := card_pos.mpr o.1.1
  have l := limits o
  rw [card_empty,card_singleton]
  exact ⟨singleton_subset_iff.mpr d,o.1.2.1,by omega,empty_subset _,by omega⟩

end Hex.Honey.Grow
