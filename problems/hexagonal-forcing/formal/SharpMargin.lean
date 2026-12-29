import PositiveMass
import FullQuota

/-! A numerical neighbourhood of the joint minimum in which the
geometry is forced to be flat for every perfect matching. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


theorem near_shape (T : DefectTables) (hk : 3≤k) (a : Optimal D.A k)
    (p : 362*(maxima D.A).card≤649*J k) :
    (∀ i, (D.figures i).D=0) ∧ Fintype.card D.Area=2*((k-3)/4)+1 ∧
      D.Binary ∧ D.thirteens.card≤(k-3)/4 ∧ ∀ i, ∀ t ∈ D.joint i, 0≤D.valence i t := by
  have d (i) : (D.figures i).D=0 := by
    by_contra e
    exact p.not_gt (D.defect_margin T hk a (Nat.pos_of_ne_zero e))
  have b := D.binary_if_flat hk a d
  exact ⟨d,D.area_count_flat hk a d,b,D.quota_bound hk a d,
    fun _ _ h => D.binary_nonneg hk a b h⟩

end Hex.Honey.World
