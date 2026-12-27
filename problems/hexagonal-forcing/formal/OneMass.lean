import SpectrumCheck
import FirstTables

/-! Isometry invariance of total counts and the one-cell case. -/
namespace Hex.Honey
open Finset Frontier
open scoped Classical
variable {h n m d k : ℕ} {A : Finset Pt} {L : List Pt} {p : Poly}

theorem Chart.map_maxima {c : Bool} (F : Chart c) :
    maxima (A.image F.f)=(maxima A).image (image F.point) := by
  ext X
  rw [in_maxima,mem_image]
  constructor
  · intro u
    have w := F.inverse.maximum u
    rw [F.unimage] at w
    exact ⟨_,in_maxima.mpr w,F.repoint_set X⟩
  rintro ⟨Y,y,rfl⟩
  exact F.maximum (in_maxima.mp y)

theorem Congruent.max_count {B} (e : Congruent A B) : (maxima B).card=(maxima A).card := by
  obtain ⟨c,F,rfl⟩ := e
  rw [F.map_maxima,card_image_of_injective _ (image_injective F.point_inj)]

namespace World
variable (D : World)

theorem one_block (z : D.A.card=1) : ∃ b : D.Block, ∀ c, c=b := by
  obtain ⟨v,w⟩ := D.inhabited
  obtain ⟨b,a,_⟩ := D.law.ancestor (D.lab v)
  have t : D.Ends b := D.in_gate (c:=true) a
  have e : D.room b=D.A := eq_of_subset_of_card_le (D.room_sub b)
    (z.le.trans (card_pos.mpr (D.end_non t)))
  refine ⟨b,fun c => ?_⟩
  have r : D.rep c ∈ b.val := by rw [← D.end_verts t,e];exact D.rep_active c
  exact (D.rep_lab c).symm.trans (D.labelled.mp r).2

theorem one_bin (z : D.A.card=1) :
    (maxima D.A).card=2 ∧ ∀ i, frequency D.A i=if i=1 then 2 else 0 := by
  obtain ⟨b,uniq⟩ := D.one_block z
  let C := D.coding
  let X (t : Bool) := C.send (fun _ => t)
  have eq : maxima D.A=univ.image X := by
    ext U
    rw [in_maxima,mem_image]
    constructor
    · intro u
      obtain ⟨f,_,rfl⟩ := C.decode u
      exact ⟨f b,mem_univ _,congrArg C.send (funext fun y => congrArg f (uniq y).symm)⟩
    rintro ⟨t,_,rfl⟩
    exact C.max_of (f:=fun _ => t) (fun _ _ _ => id)
  have inj : Function.Injective X := fun _ _ e => congrFun (C.inject e) b
  have k : (maxima D.A).card=2 := by rw [eq,card_image_of_injective _ inj];simp
  have cost {U} (e : Maximum (· ∈ D.A) U) (j) : PinPrice D.A U j ↔ j=1 := by
    obtain ⟨f,y,rfl⟩ := C.decode e
    have s : pins D.le f={b} := by
      ext x
      rw [mem_pins,mem_singleton,uniq x]
      refine iff_of_true ?_ rfl
      cases a : f b with
      | true => exact Or.inl ⟨a,fun t _ _ => uniq t⟩
      | false => exact Or.inr ⟨by simp [a],fun t _ _ => uniq t⟩
    rw [C.price_iff y,s,card_singleton,eq_comm]
  refine ⟨k,fun i => ?_⟩
  split
  next h =>
    have u : bin D.A i=maxima D.A := by
      ext U
      rw [in_bin,in_maxima]
      exact and_iff_left_of_imp fun x => (cost x _).mpr h
    rw [frequency,u,k]
  next h =>
    have u : bin D.A i=∅ := eq_empty_iff_forall_notMem.mpr fun _ g =>
      h ((cost (in_bin.mp g).1 _).mp (in_bin.mp g).2)
    rw [frequency,u,card_empty]

end World

theorem size_one (a : Optimal A 1) :
    (maxima A).card=2 ∧ ∀ i, frequency A i=if i=1 then 2 else 0 := by
  obtain ⟨M,p⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,p⟩
  exact D.one_bin (a.2.2.2.trans main_result.1)

end Hex.Honey
