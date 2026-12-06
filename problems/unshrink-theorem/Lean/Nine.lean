import Nine.Reduction
import Nine.Sharpness
import Nine.PathCover
import Nine.PathCapacity
import Nine.LegalFire
import Nine.Layers.L27
import Nine.Layers.L28
import Nine.Layers.L29
import Nine.Layers.L30
import Nine.Layers.L31
import Nine.Layers.L32
import Nine.Layers.L33
import Nine.Layers.L34
import Nine.Layers.L35
import Nine.Layers.L36

namespace Nine

theorem verified_cores (m : Nat) (lo : 27 ≤ m) (hi : m ≤ 36) : CoreCase m := by
  have hm : m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 ∨ m = 34 ∨ m = 35 ∨ m = 36 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core27
  · exact core28
  · exact core29
  · exact core30
  · exact core31
  · exact core32
  · exact core33
  · exact core34
  · exact core35
  · exact core36

/-- Universal odd-number partition theorem for nine targets in their given order. -/
theorem partition_nine (m : Nat) (ts : List Nat) (len : ts.length = 9)
    (lo : ∀ a ∈ ts, 78 ≤ a) (total : ts.sum = m*m) : Partition (odds m) ts :=
  universal_of_core verified_cores m ts len lo total

/-- The least uniform lower bound on the nine prescribed sums is exactly 78. -/
theorem threshold_iff (L : Nat) :
    (∀ (m : Nat) (ts : List Nat), ts.length = 9 →
      (∀ a ∈ ts, L ≤ a) → ts.sum = m*m → Partition (odds m) ts) ↔ 78 ≤ L := by
  refine ⟨threshold_lower_bound L, ?_⟩
  intro h m ts len lo total
  exact partition_nine m ts len (fun a ha => h.trans (lo a ha)) total

/-- A nine-path forest above the threshold can be burned in m rounds
exactly when its order is at most m². -/
theorem burnsIn_iff_rounds (m : Nat) (ts : List Nat) (len : ts.length = 9)
    (lo : ∀ a ∈ ts, 78 ≤ a) : BurnsIn m ts ↔ ceilSqrt ts.sum ≤ m :=
  ⟨fun h => (ceilSqrt_le_iff _ _).2 (size_le_of_burnsIn h),
   fun h => burnsIn_of_square_extension partition_nine m ts len lo ((ceilSqrt_le_iff _ _).1 h)⟩

private theorem ceilSqrt_square (m : Nat) : ceilSqrt (m*m) = m :=
  Nat.le_antisymm ((ceilSqrt_le_iff _ _).2 (Nat.le_refl _))
    (Nat.mul_self_le_mul_self_iff.mp ((ceilSqrt_le_iff _ _).1 (Nat.le_refl _)))

/-- The graph-burning threshold for nine paths, including nonsquare orders. -/
theorem path_threshold_iff (L : Nat) :
    (∀ ts : List Nat, ts.length = 9 → (∀ a ∈ ts, L ≤ a) →
      BurnsIn (ceilSqrt ts.sum) ts) ↔ 78 ≤ L := by
  constructor
  · intro h
    apply threshold_lower_bound L
    intro m ts len lo sq
    exact partition_of_burnsIn sq (by simpa only [sq, ceilSqrt_square] using h ts len lo)
  · intro sufficient ts len lo
    exact burnsIn_ceilSqrt_of_square partition_nine ts len (fun a ha => sufficient.trans (lo a ha))

/-- At each round the new source must be an unburned vertex. -/
theorem legal_rounds_iff (m : Nat) (ts : List Nat) (len : ts.length = 9)
    (lo : ∀ a ∈ ts, 78 ≤ a) : LegallyBurnableBy m ts ↔ ceilSqrt ts.sum ≤ m := by
  constructor
  · intro h
    obtain ⟨k, hk, hb⟩ := (legallyBurnableBy_iff m ts).1 h
    exact ((burnsIn_iff_rounds k ts len lo).1 hb).trans hk
  · intro h
    exact legallyBurnableBy_of_burnsIn ((burnsIn_iff_rounds m ts len lo).2 h)

/-- Sharp threshold for the original, round-by-round graph-burning process. -/
theorem legal_threshold_iff (L : Nat) :
    (∀ ts : List Nat, ts.length = 9 → (∀ a ∈ ts, L ≤ a) →
      LegallyBurnableBy (ceilSqrt ts.sum) ts) ↔ 78 ≤ L := by
  constructor
  · intro h
    apply threshold_lower_bound L
    intro m ts len lo sq
    apply partition_of_burnsIn sq
    apply (legallyBurnableBy_iff_burnsIn_of_square sq).1
    simpa only [sq, ceilSqrt_square] using h ts len lo
  · intro h ts len lo
    exact (legal_rounds_iff _ ts len (fun a ha => h.trans (lo a ha))).2 (Nat.le_refl _)

/-- The Unshrink Theorem: the sharp threshold for legally burning nine paths. -/
theorem unshrink_theorem (L : Nat) :
    (∀ ts : List Nat, ts.length = 9 → (∀ a ∈ ts, L ≤ a) →
      LegallyBurnableBy (ceilSqrt ts.sum) ts) ↔ 78 ≤ L :=
  legal_threshold_iff L

end Nine
