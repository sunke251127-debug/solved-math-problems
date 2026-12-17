import Patterns.TiltFull

/-! Strict approximation obtained by multiplying coefficient i by
z^(i(m-i)), z > 1. The exponent is symmetric under reflection. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

/-- Positivity, log-concavity and convexity of both adjacent ratios.
The forward ratio at the right endpoint is zero. -/
structure Ref (m : ℕ) (f : Coeffs) : Prop extends Base m f, Row m f where
  up : Forward m f
  down : Forward m (rev m f)

variable {m i : ℕ} {a f : Coeffs} {z : ℝ}

def arch (m : ℕ) (z : ℝ) (a : Coeffs) (i : ℕ) := z^(i*(m-i))*a i

theorem arch_rev (m : ℕ) (z : ℝ) (a : Coeffs) :
    rev m (arch m z a) = arch m z (rev m a) := by
  funext i
  rcases le_or_gt i m with h|h
  · rw [rev_val _ h,arch,arch,rev_val _ h,show m-(m-i)=i by omega,mul_comm (m-i)]
  · simp [rev,arch,h.not_ge]

private theorem powers (h : i+2 ≤ m) :
    i*(m-i)+(i+2)*(m-(i+2))+2 = 2*((i+1)*(m-(i+1))) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h
  rw [hu,show i+2+u-i=u+2 by omega,show i+2+u-(i+2)=u by omega,
    show i+2+u-(i+1)=u+1 by omega]
  ring

private theorem arch_cross (h : i+2 ≤ m) (a : Coeffs) (z : ℝ) :
    arch m z a (i+1)^2 = z^(i*(m-i))*z^((i+2)*(m-(i+2)))*z^2*a (i+1)^2 := by
  rw [arch,mul_pow,← pow_mul,← pow_add,← pow_add,powers h,mul_comm 2]

theorem Row.arch (ha : Row m a) (hz : 1 ≤ z) : Row m (Relative.arch m z a) := by
  have hp : 0 < z := zero_lt_one.trans_le hz
  have he (i : ℕ) : 0 < Relative.arch m z a i ↔ 0 < a i :=
    mul_pos_iff_of_pos_left (pow_pos hp _)
  refine of_adj (fun i => mul_nonneg (pow_nonneg hp.le _) (ha.nn i))
    (fun i hi => by simp [Relative.arch,ha.off i hi]) ?_ ?_
  · intro i j k hl hu hi hk
    exact (he _).mpr (ha.interval hl hu ((he _).mp hi) ((he _).mp hk))
  · intro i
    by_cases h : i+2 ≤ m
    · rw [arch_cross h,Relative.arch,Relative.arch,mul_mul_mul_comm,mul_assoc _ (z^2)]
      exact mul_le_mul_of_nonneg_left ((ha.adj i).trans (le_mul_of_one_le_left
        (sq_nonneg _) (one_le_pow₀ hz))) (by positivity)
    · rw [show Relative.arch m z a (i+2)=0 by simp [Relative.arch,ha.off _ (by omega : m < i+2)],
        mul_zero]
      exact sq_nonneg _

private theorem arch_second (_h : i+2 ≤ m) (ha : Base m a) (z : ℝ) :
    z^2*arch m z a (i+1)*arch m z a (i+3) =
      (z^((i+2)*(m-(i+2))))^2*a (i+1)*a (i+3) := by
  by_cases he : i+3 ≤ m
  · have hh := powers (i := i+1) he
    rw [arch,arch,← pow_mul,mul_comm _ 2,← hh,pow_add,pow_add]
    ring
  · simp [arch,ha.off _ (by omega : m < i+3)]

private theorem arch_curve (h : i+2 ≤ m) (ha : Base m a) (z : ℝ) :
    z^2*curve (arch m z a) i =
      z^(i*(m-i))*(z^((i+2)*(m-(i+2))))^2 *
        (curve a i + (z^2-1)*((z^2+1)*a (i+1)^2*a (i+2) - 2*a i*a (i+2)^2)) := by
  have e := arch_second h ha z
  unfold curve
  rw [arch_cross h]
  generalize arch m z a (i+1) = u at e ⊢
  generalize arch m z a (i+3) = v at e ⊢
  rw [arch,arch]
  linarith only [congrArg (fun x => z^(i*(m-i))*a i*x) e]

private theorem strict_arch (ha : Base m a) (hr : Row m a) (hc : Forward m a)
    (hz : 1 < z) : StrictForward m (arch m z a) := by
  intro i hi
  have hp : 0 < z := zero_lt_one.trans hz
  apply pos_of_mul_pos_right _ (sq_nonneg z)
  rw [arch_curve hi ha]
  have ht : 1 < z^2 := by nlinarith
  have h₁ := ha.pos (i+1) (by omega)
  have h₂ := ha.pos (i+2) hi
  refine mul_pos (by positivity) (add_pos_of_nonneg_of_pos (hc i hi)
    (mul_pos (sub_pos.mpr ht) (sub_pos.mpr ?_)))
  linarith only [mul_le_mul_of_nonneg_right (hr.adj i) h₂.le,
    mul_lt_mul_of_pos_right ht (mul_pos (pow_pos h₁ 2) h₂)]

theorem Ref.strict (hf : Ref m f) (hz : 1 < z) : StrictRef m (arch m z f) := by
  have hp : 0 < z := zero_lt_one.trans hz
  have ha : Base m (arch m z f) :=
    ⟨fun i hi => mul_pos (pow_pos hp _) (hf.pos i hi),fun i hi => by simp [arch,hf.off i hi]⟩
  have hh := hf.toRow.arch hz.le
  exact { toBase := ha, nn := hh.nn, cross := hh.cross
          up := strict_arch hf.toBase hf.toRow hf.up hz
          down := by
            rw [arch_rev]
            exact strict_arch hf.toBase.rev hf.toRow.rev hf.down hz }

end Patterns.Relative
