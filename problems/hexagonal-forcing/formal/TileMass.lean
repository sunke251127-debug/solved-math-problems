import LocalPalette
import FullQuota

/-! On a saturated system the clipped cell test is equivalent to
the local equality in the transfer lower bound. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


open Grow

private theorem scales (hk : 3≤k) (a : Optimal D.A k) (i : D.Area)
    (d : (D.figures i).D=0) (q : (D.figures i).q=6+2*D.fee i) :
    (D.clip i).card = 22+9*D.fee i ∧ D.target i=3+(D.fee i:ℤ) := by
  have z := D.region_list hk a.2.2.1 a.2.2.2 i
  have w := (D.clip_card (D.optimal_compact hk a i)).2
  have u := D.fee_cast hk a i
  rw [gap,d] at u
  unfold Region.listed at z
  omega

theorem tile_mass (s : SingleSix) (hk : 3≤k) (a : Optimal D.A k)
    (d : (D.figures i).D=0) (q : (D.figures i).q=6+2*D.fee i)
    (e : (D.joint i).Nonempty) :
    (D.rows i).card=64*2^D.fee i ↔ Within tileBank (D.clip i) := by
  have h := D.fee_rest hk a i
  have v := D.fee_cast hk a i
  obtain ⟨z,t⟩ := D.scales hk a i d q
  rw [tile_sized s]
  rcases (show D.fee i=0 ∨ D.fee i=1 ∨ D.fee i=2 ∨ D.fee i=3 by omega) with f|f|f|f
  · have g := (D.standard_away hk a f).resolve_left (fun b => by
      have := (D.atHub.mp b.1).1
      omega)
    rw [show (D.clip i).card=22 by omega,f]
    simpa using D.six_cells_iff hk a g
  · rw [show (D.clip i).card=31 by omega,f]
    have r := D.eight_iff hk a (i:=i) (by omega) (by omega) d e
    simpa [EightCells] using r
  · have c : (D.clip i).card=40 := by omega
    have o := D.clipped_optimal (i:=i) (p:=5) hk a (by decide) (by omega)
      (by rw [c,formula];decide)
    rw [c,f,D.clip_mass (D.optimal_compact hk a i)]
    simp [JointOptimal,o,complete5.2.1]
  have c : (D.clip i).card=49 := by omega
  have o := D.clipped_optimal (i:=i) (p:=6) hk a (by decide) (by omega)
    (by rw [c,formula];decide)
  rw [c,f,D.clip_mass (D.optimal_compact hk a i)]
  simp [JointOptimal,o,J_six_of s]

end Hex.Honey.World
