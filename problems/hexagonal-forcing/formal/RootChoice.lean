import RootTables
import EightBounds
import OtherBounds

/-! Exhaustive comparison at every corner, for an arbitrary optimal
system with one unit of slack. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}
variable {G U R I : Finset D.Gate} {c : ℕ}

variable {n : ℕ}

structure CornerLaw (i : D.Area) : Prop where
  even : (D.zeroPorts i).card%2=0
  eight : (D.figures i).q=8 → D.zeroPorts i=∅
  tests : ∀ K ⊆ D.joint i, D.SharpCorner i K

theorem sharp_fail (h : (D.figures i).q ≠ 8)
    (l : 2*(Y K.card ((D.zeroPorts i).card/2)).sum < D.cornerSum i K) :
    D.SharpCorner i K :=
  ⟨l.le,iff_of_false l.ne' (fun x => h x.1)⟩

theorem root_choice (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap i=1) :
    D.CornerLaw i := by
  obtain ⟨l,y,_,u,d,w⟩ := D.one_root p a g
  have hk : 3 ≤ 4*n+4 := by omega
  refine ⟨by omega,fun _ => card_eq_zero.mp (by omega),fun K q => ?_⟩
  rcases w with w|w|w
  · have m := D.atHub.mpr ⟨w,d⟩
    have b := Charge.Menu2A.checked.quiet_hub (by decide +kernel)
      (D.optimal_compact hk a i) l.sep (D.four_cells hk a m)
    apply D.sharp_fail (by omega)
    rw [show (D.zeroPorts i).card/2=2 by omega]
    exact D.four_strict b (by omega) w q
  · apply D.sharp_fail (by omega)
    rw [show (D.zeroPorts i).card/2=1 by omega]
    exact D.six_strict (D.middle_rows hk a l.sep w d) (by omega) q
  exact D.eight_bound w (by omega) (D.eight_rows hk a g w d (D.joint_exists (by omega) i)) q

end Hex.Honey.World
