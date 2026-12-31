import TideIntegral

/-! The coefficient at two counts the one-region terminals, with no interference from longer arms. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

open Books.Sections
variable {i : D.Area} {t : D.Gate}

theorem two_iff (hk : 3≤k) (a : Optimal D.A k) (h : i ∈ D.adjacentAreas t) :
    Holds D i t 2 ↔ D.numRegion t=1 := by
  constructor
  · rintro ⟨R,S,c,z⟩
    have f := card_le_card (D.shore_ends c)
    have y := (D.six_cells hk a.2.2.1 a.2.2.2 t).2.1
    have g := card_pos.mpr (show (D.adjacentAreas t).Nonempty from ⟨i,h⟩)
    rw [D.area_card] at g
    omega
  intro w
  have u : (D.adjacentAreas t).card≤1 := by rw [D.area_card,w]
  have c : D.IsCut i t {t} ∅ := by
    refine ⟨mem_singleton_self _,notMem_empty _,?_⟩
    intro j x v
    simp only [mem_singleton,notMem_empty,false_or]
    exact ⟨fun e => ⟨card_le_one.mp u j (D.at_area.mpr (e ▸ v)) i h,e⟩,And.right⟩
  exact ⟨_,_,c,by rw [D.section_volume hk a h c,sum_empty]⟩

theorem two_count (hk : 3≤k) (a : Optimal D.A k) :
    (read D.A 2).card=(D.forks 1).card := by
  rw [exact_count hk a,tally,World.forks,count_sum]
  refine sum_congr rfl fun t _ => ?_
  have g (i) (h : i ∈ D.adjacentAreas t) :
      (if Holds D i t 2 then 1 else (0:ℕ))=(if D.numRegion t=1 then 1 else 0) := by
    simp only [two_iff hk a h]
  rw [sum_congr rfl g,sum_const,nsmul_eq_mul,D.area_card]
  rw [Nat.cast_id]
  split <;> simp_all only [mul_one,mul_zero]

end Shores

end Hex.Honey
