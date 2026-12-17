import Patterns.LengthEquality

/-! Strictness for the mixed comparison at every stride when a
geometric prefix fails. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

variable {m : Coeffs} {i j s n : ℕ}

theorem Kernel.strict_tp (hm : Kernel m) (h : 0 < m 1) (hs : 1 ≤ s)
    (hi : s+1 ≤ i) (hij : i < j)
    (hp : 0 < parts m s j) (hf : ¬GeometricThrough m (j+1-s)) :
    normalized m j s * normalized m i (s+1) <
      normalized m i s * normalized m j (s+1) := by
  have hb := hm.bend h hs (n := j-1) (by omega)
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]) (by rwa [show j-1+2-s=j+1-s by omega])
  unfold Bend at hb
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hb
  have hq : 0 < parts m (s+1) i := hm.next h hs hp hi (by omega)
  have hr : 0 < parts m (s+1) j := hm.next h hs hp (by omega) (by omega)
  have ht := (hm.factors s hs).order i (j-1) (by omega)
  change reserve s _ (j-1)*parts m (s+1) i ≤ reserve s _ i*parts m (s+1) (j-1) at ht
  have hu : reserve s (parts m s) j * parts m (s+1) i <
      reserve s (parts m s) i * parts m (s+1) j := by
    have hv : 0 < parts m (s+1) (j-1) := hm.next h hs hp (by omega) (by omega)
    apply lt_of_mul_lt_mul_right _ hv.le
    linarith only [mul_lt_mul_of_pos_right hb hq,mul_le_mul_of_nonneg_right ht hr.le]
  rw [reserve_scale m hs (by omega : s ≤ i),reserve_scale m hs (by omega : s ≤ j),
    parts_scale m (by omega) hi,parts_scale m (by omega) (by omega : s+1 ≤ j),Nat.add_sub_cancel] at hu
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (s:ℝ)*((i-1).choose s:ℝ)*((j-1).choose s:ℝ) by positivity)
  linarith only [hu]

theorem Kernel.strict_diagonal (hm : Kernel m) (h : 0 < m 1) (hs : 1 ≤ s)
    (hn : s+2 ≤ n) (d : ℕ) (hp : 0 < parts m (s+1) (n+d))
    (hf : ¬GeometricThrough m (n+d+d+1-s)) :
    normalized m (n+d+d) s * normalized m n (s+2) < normalized m (n+d) (s+1)^2 := by
  have ht : 1 ≤ s+1 := by omega
  cases d with
  | zero =>
    exact lt_of_le_of_ne (hm.ultra hs hn) (fun he => hf ((hm.ultra_equality_iff h hs hn hp).mp he))
  | succ d =>
    let a := d+1
    have hm' := (normalized_pos ht (by omega : s+1 ≤ n+a)).mpr hp
    by_cases hz : 0 < normalized m (n+a+a) s * normalized m n (s+2)
    · have hl := pos_of_mul_pos_left hz (normalized_nn hm (by omega) _)
      have hr := pos_of_mul_pos_right hz (normalized_nn hm hs _)
      have hq := (normalized_pos hs (by omega)).mp hl
      have hx := hm.strict_tp h hs (by omega : s+1 ≤ n+a) (by unfold a; omega : n+a < n+a+a) hq hf
      have hy := hm.tp ht hn (by omega : n ≤ n+a)
      have hh := hm.span ht (by omega : s+1 ≤ n) (by omega : n ≤ n+a) a
      have hu := (normalized_pos ht (by omega : s+1 ≤ n)).mpr
        (hm.down h ht hp (by omega) (by omega))
      have hv := (normalized_pos hs (by omega : s ≤ n+a)).mpr
        (hm.down h hs hq (by omega) (by omega))
      refine lt_of_lt_of_le ?_ (hm.ultra hs (by omega : s+2 ≤ n+a))
      apply lt_of_mul_lt_mul_right _ (mul_pos hu hm').le
      change normalized m (n+a+a) s * _ * _ < normalized m (n+a) s * normalized m (n+a) (s+2) * _
      change normalized m (n+a) (s+1) * normalized m n (s+2) ≤
        normalized m n (s+1) * normalized m (n+a) (s+2) at hy
      linarith only [mul_lt_mul_of_pos_right hx (mul_pos hr hu),
        mul_le_mul_of_nonneg_right hy (mul_nonneg hv.le hm'.le),
        mul_le_mul_of_nonneg_right hh (mul_nonneg hv.le hr.le)]
    · exact lt_of_le_of_lt (le_of_not_gt hz) (pow_pos hm' 2)

end Patterns.Length
