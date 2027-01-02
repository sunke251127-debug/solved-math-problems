import Patterns.RecoveryWays

/-!
# Removing the common binomial count from the comparison

The right count is bounded by C times the shifted binomial,
the middle count from below by D times the ordinary binomial.
A/d bounds the slot and left factors after division by D squared.
-/

noncomputable section
namespace Patterns.Weighted.Recovery

theorem squeeze {T b K W d C D L M R A : ℕ} (hb : 2 ≤ b) (hd : 0 < D)
    (hm : D*ways T b ≤ M) (hr : R ≤ C*ways (T+2) (b-2))
    (hl : d*K*L*C*W ≤ A*D^2)
    (he : A*b*(b-1) < 4*d*mass T b) : K*L*R*W < 4*M^2 := by
  let t := (T+1)*(T+2)
  have hu := right_shift T hb
  have hv := Nat.mul_lt_mul_of_pos_right he
    (show 0 < D^2*ways T b from Nat.mul_pos (by positivity) (ways_pos T b))
  apply cancel_right (d:=d*t)
  calc
    _ ≤ K*L*(C*ways (T+2) (b-2))*W*(d*t) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr))
    _ = d*K*L*C*W*(t*ways (T+2) (b-2)) := by ring
    _ ≤ A*D^2*(b*(b-1)*ways T b) :=
      Nat.mul_le_mul hl hu.le
    _ = A*b*(b-1)*(D^2*ways T b) := by ring
    _ < 4*d*mass T b*(D^2*ways T b) := hv
    _ = 4*(D*ways T b)^2*(d*t) := by unfold mass t; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2))

theorem compare_flat {T b K W L M R : ℕ} (hb : 2 ≤ b) (hm : ways T b ≤ M)
    (hr : R ≤ ways (T+2) (b-2)) (he : K*L*W*b*(b-1) < 4*mass T b) :
    K*L*R*W < 4*M^2 := by
  apply squeeze (T:=T) (C:=1) (D:=1) (d:=1) (A:=K*L*W) hb one_pos
  · rwa [one_mul]
  · rwa [one_mul]
  · simp
  rwa [mul_one]

end Patterns.Weighted.Recovery
