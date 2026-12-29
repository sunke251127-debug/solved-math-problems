import OrderMap

/-! The reachability order from a perfect matching can be recovered
from the family of maximum independent sets on the original vertices.
In particular changing the matching does not change any block as a set. -/
namespace Hex.Honey
open Finset Relation
open scoped Classical
set_option autoImplicit false
variable {A : Finset Pt} {u v : V}

def ImpliesAt (A : Finset Pt) (u v : V) :=
  ∀ X, Maximum (· ∈ A) X → truth X u=true → truth X v=true

namespace World
variable (D E : World)

theorem truth_back {f : State} (a : Legal D.patch f) {x : V} (m : x ∈ D.U) :
    truth (selected D.pairs f) x=f x := by
  have h : truth (selected D.pairs f) x=x.1 ↔ f x=x.1 := by
    rw [truth_mem,selected_iff D.pm D.named a,and_iff_right (D.live_iff.mpr m)]
  cases p : x.1 <;> rw [p] at h
  · exact Bool.eq_iff_iff.mpr (by simpa using not_congr h)
  exact Bool.eq_iff_iff.mpr h

theorem reach_iff (a : u ∈ D.U) (b : v ∈ D.U) :
    D.R u v ↔ ImpliesAt D.A u v := by
  constructor
  · intro p X h
    exact monotone_path (D.legal.mp (truth_legal D.pm D.named h)) p
  intro h
  let f : State := fun w => decide (D.R u w)
  have s : Legal D.patch f := by
    apply D.legal.mpr
    intro i j p g
    exact decide_eq_true ((of_decide_eq_true g : D.R u i).tail p)
  have l := h _ (selected_max D.pm D.named s)
  rw [D.truth_back s a,D.truth_back s b] at l
  exact of_decide_eq_true (show decide (D.R u v)=true from l (decide_eq_true .refl))

theorem reach_same (e : D.A=E.A) (a : u ∈ D.U) (b : v ∈ D.U) :
    D.R u v ↔ E.R u v := by
  have au : u ∈ E.U := by rw [← show D.U=E.U from congrArg verts e];exact a
  have bv : v ∈ E.U := by rw [← show D.U=E.U from congrArg verts e];exact b
  rw [D.reach_iff a b,E.reach_iff au bv,e]

theorem part_same (e : D.A=E.A) (a : u ∈ D.U) : D.part u=E.part u := by
  ext v
  rw [mem_part,mem_part,← show D.U=E.U from congrArg verts e]
  exact and_congr_right fun b => and_congr (D.reach_same E e a b) (D.reach_same E e b a)

theorem blocks_same (e : D.A=E.A) : D.allParts=E.allParts := by
  have u : D.U=E.U := congrArg verts e
  unfold allParts
  rw [← u]
  exact image_congr (fun _ x => D.part_same E e x)

theorem label_same (e : D.A=E.A) (a : u ∈ D.U) :
    (D.lab u).val=(E.lab u).val := by
  have t : u ∈ E.U := by rw [← show D.U=E.U from congrArg verts e];exact a
  rw [D.lab_set a,E.lab_set t,D.part_same E e a]

end World
end Hex.Honey
