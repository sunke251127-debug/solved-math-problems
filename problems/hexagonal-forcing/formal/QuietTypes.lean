import QuietSets
import RootTables

/-! The five matched six-port types. On three of them even the
all-off count is sufficient. Only two need the test on sublists. -/
namespace Hex.Honey.Charge
open Frontier
theorem Verified.quiet_floor {m : ℕ} {R : Matrix m} {L : List Tag}
    {P : List (Fin m × Bool)} {D : World} {i : D.Area} {B : List Pt} {n : ℕ}
    (a : Verified B R 0 L P) (z : n ≤ quiet L P)
    (h : (D.sector i).Compact) (d : D.Separated) (b : Congruent B.toFinset (D.clip i)) :
    n ≤ (D.cold i).card := by
  obtain ⟨_,F,y⟩ := b
  obtain ⟨C⟩ := a.key
  obtain ⟨K⟩ := D.region_key h C F y.symm
  exact z.trans (a.off K (a.full_flag K d))
end Hex.Honey.Charge

namespace Hex.Honey.World
open Finset Charge Grow
open scoped Classical
variable (D : World) {i : D.Area} {k : ℕ}
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000

theorem floorSix_max (n : ℕ) : floorSix n ≤ 21 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | n+6 => exact (show 13 ≤ 21 by decide)

theorem flat_reserve (e : 21 ≤ (D.cold i).card) : D.ReserveLaw i floorSix :=
  fun _ h => (floorSix_max _).trans (e.trans (card_le_card (D.reserve_anti _ h)))

theorem quiet_A : reserveTest Mid3A.tags Mid3A.posts floorSix := by
  unfold reserveTest
  decide +kernel

theorem quiet_C : reserveTest Mid3C.tags Mid3C.posts floorSix := by
  unfold reserveTest
  decide +kernel

theorem reserve_six (hk : 3≤k) (a : Optimal D.A k) (s : D.Separated)
    (q : (D.figures i).q=6) (d : (D.figures i).D=0) : D.ReserveLaw i floorSix := by
  have h := D.optimal_compact hk a i
  obtain ⟨L,w,e⟩ := match_six h q d
  simp only [Grow.matchList,bests3,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,or_assoc] at w
  rcases w with rfl|rfl|rfl|rfl|rfl
  · exact Mid3A.checked.reserve_full quiet_A h s e
  · exact D.flat_reserve (Mid3B.checked.quiet_floor (by decide +kernel) h s e)
  · exact Mid3C.checked.reserve_full quiet_C h s e
  · exact D.flat_reserve (Mid3D.checked.quiet_floor (by decide +kernel) h s e)
  exact D.flat_reserve (Mid3E.checked.quiet_floor (by decide +kernel) h s e)

end Hex.Honey.World
