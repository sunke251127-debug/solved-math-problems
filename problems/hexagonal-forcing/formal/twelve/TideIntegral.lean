import TideWeight

/-! Sum any integer-valued function of the volume over all incidences by using only the geometric histogram. -/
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
variable {i : D.Area} {t : D.Gate} {m n : ℕ}

theorem one_volume (hk : 3≤k) (a : Optimal D.A k) (h : i ∈ D.adjacentAreas t)
    (b : Holds D i t m) (g : Holds D i t n) : m=n := by
  obtain ⟨p,U,e,rfl⟩ := Inc.exists_at h b
  obtain ⟨q,V,v,rfl⟩ := Inc.exists_at h g
  exact congrArg Finset.card (e.same hk a v).2

noncomputable def meter (A : Finset Pt) (f : ℕ → ℤ) : ℤ :=
  ∑ m ∈ range (A.card+1), ((read A m).card:ℤ)*f m

theorem change_meter (hk : 3≤k) (a : Optimal D.A k)
    (f : ℕ → ℤ) (g : D.Area → D.Gate → ℤ)
    (e : ∀ i t, i ∈ D.adjacentAreas t → ∀ m, Holds D i t m → f m=g i t) :
    meter D.A f=∑ t, ∑ i ∈ D.adjacentAreas t, g i t := by
  simp only [meter,exact_count hk a,tally,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro i h
  obtain ⟨R,S,c⟩ := D.tree_cut h
  let x := (D.sectionCells R S).card
  have m : x ∈ range (D.A.card+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (D.shore_sub R S)))
  have b : Holds D i t x := ⟨R,S,c,rfl⟩
  rw [sum_eq_single_of_mem x m,if_pos b,Nat.cast_one,one_mul,e i t h x b]
  intro y _ n
  rw [if_neg (show ¬Holds D i t y from fun l => n (one_volume hk a h l b)),Nat.cast_zero,zero_mul]

theorem stamp_bound (hk : 3≤k) (a : Optimal D.A k) (h : 0<(read D.A m).card) :
    stamp m≤2*((k-3)%4)+1 := by
  obtain ⟨U,u⟩ := card_pos.mp h
  obtain ⟨rfl,p,s⟩ := mem_read.mp u
  obtain ⟨i,t,b⟩ := (side_iff hk a).mp s
  have f := b.member
  obtain ⟨_,_,R,S,c,rfl⟩ := b
  exact (D.stamp_identity hk a f c).2

end Shores

end Hex.Honey
