import ShoreRead

/-! The full directed side histogram of an optimal drawing can be computed without a matching. Sum over true incidences or over recognized components. -/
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
variable {i : D.Area} {t : D.Gate} {m : ℕ}

theorem Fits.swap (hk : 3≤k) (a : Optimal D.A k) (h : i ∈ D.adjacentAreas t) (m : ℕ) :
    (∑ U ∈ read D.A m, if Fits D i t U then 1 else 0)=if Holds D i t m then 1 else 0 := by
  split
  next l =>
    obtain ⟨p,U,e,r⟩ := Inc.exists_at h l
    have s := mem_read.mpr ⟨r,p,e.side hk a⟩
    rw [sum_eq_single_of_mem U s,if_pos (show Fits D i t U from ⟨_,e⟩)]
    intro V _ d
    refine if_neg ?_
    rintro ⟨q,b⟩
    exact d (b.same hk a e).2
  next l =>
    exact sum_eq_zero fun V v => if_neg (fun b => l (Fits.holds b (mem_read.mp v).1))

theorem exact_count (hk : 3≤k) (a : Optimal D.A k) (m : ℕ) :
    (read D.A m).card=tally D m := by
  calc
    _ = ∑ _U ∈ read D.A m, (1:ℕ) := by simp
    _ = ∑ U ∈ read D.A m, ∑ t, ∑ i ∈ D.adjacentAreas t,
          if Fits D i t U then 1 else 0 :=
        sum_congr rfl fun _ l => (Fits.one hk a l).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro t _
      rw [sum_comm]
      exact sum_congr rfl fun i h => Fits.swap hk a h m

theorem side_at (hk : 3≤k) (a : Optimal D.A k) (h : i ∈ D.adjacentAreas t)
    (l : Holds D i t m) : ∃ U ∈ read D.A m, Fits D i t U := by
  obtain ⟨p,U,e,r⟩ := Inc.exists_at h l
  exact ⟨U,mem_read.mpr ⟨r,p,e.side hk a⟩,p,e⟩

end Shores

end Hex.Honey
