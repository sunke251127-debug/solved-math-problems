import ClipMass
import ShapeBank
import OneMass

/-! Lower bounds on individual leaves by counting the local states
after putting back the two cells of the shared terminal. -/
namespace Hex.Honey
open Finset Grow Frontier
set_option autoImplicit false

namespace Grow
def CappedAtLeast (n : ℕ) (B : List Pt) :=
  n ≤ (maxima (B++basePair).toFinset).card

theorem cap_bound {B L : List Pt} {g : Pose} {n h : ℕ} {p : Poly} (z : Report L h p)
    (a : aligned L (B++basePair) g=true) (u : n ≤ Poly.total p) : CappedAtLeast n B := by
  unfold CappedAtLeast
  rw [(aligned_congr a).max_count,z.count]
  exact u
end Grow

namespace World
variable (D : World) {i : D.Area} {t : D.Gate}

theorem branch_lower {S : Stock} {n : ℕ} (h : (D.sector i).Compact) (w : D.joint i={t})
    (s : D.BranchList i t S) (b : OnStock (CappedAtLeast n) S) :
    n ≤ (D.rows i).card := by
  obtain ⟨B,m,e⟩ := D.branch_clip h (D.at_joint.mp (show t ∈ D.joint i by simp [w])).1 s
  rw [D.clip_mass h,e.max_count]
  exact b B m

end World
end Hex.Honey
