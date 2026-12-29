import SixProfiles
import Sextet
import MenuResult
import OuterCeiling

/-! Even leaves with a balanced split pay their full ordinary cost.
Their number of local assignments can be bounded independently of
the particular bridge and the matching. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}
variable {S : Finset D.Area} {f g : D.Block → Bool}
set_option maxHeartbeats 1000000


theorem six_leaf_regular (hk : 3≤k) (a : Optimal D.A k)
    (w : D.joint i={t}) (q : (D.figures i).q=6) : D.StandardSix i := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have s := D.separated (by omega) l
  obtain ⟨_,x,y⟩ := D.side_totals hk l z
  have b := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at b
  have d : (D.figures i).D=0 := by omega
  let c := !D.hue t.val
  have n : c ≠ D.hue t.val := by unfold c;cases D.hue t.val <;> decide
  have f : D.target i=3 := by
    rw [D.target_eq s x y c]
    rw [sum_congr (g:=fun _ => (1:ℤ)) rfl
      (fun _ v => D.private_weight s v (D.lone_opposite (t:=t) (by simp [w]) (by simp [w]) s n v))]
    simp [D.six_split s (D.optimal_compact hk a i) q d]
  have u : D.gap i=0 := by unfold gap;omega
  exact ((D.gap_rule hk l z i).2.2 u).resolve_left (fun h => by
    have := (D.atHub.mp h.1).1
    omega)

theorem six_leaf_mass (hk : 3≤k) (a : Optimal D.A k) (w : D.joint i={t})
    (q : (D.figures i).q=6) : 64 ≤ (D.rows i).card := by
  rcases D.six_rows hk a (D.six_leaf_regular hk a w q) (by simp [w]) with h|h
  · exact h.1.ge
  obtain ⟨j,x,_⟩ := h.2
  omega

theorem eight_leaf_mass (hk : 3≤k) (a : Optimal D.A k) (w : D.joint i={t})
    (q : (D.figures i).q=8) (g : D.gap i=1) : 128 ≤ (D.rows i).card := by
  have d := ((D.more_sizes hk a i).2.2 q).2
  rcases D.eight_rows hk a g q d (by simp [w]) with h|h
  · exact h.1.ge
  obtain ⟨j,x,_⟩ := h.2
  omega

end Hex.Honey.World
