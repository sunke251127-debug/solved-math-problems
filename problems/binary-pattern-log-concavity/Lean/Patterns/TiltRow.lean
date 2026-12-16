import Patterns.LengthConverse
import Mathlib.Analysis.SpecificLimits.Basic

/-! Relative log-concavity on a finite reference interval. We keep
the multiplier as a separate sequence, so all constraints are closed
and the endpoints of its positive support are free to move. -/

noncomputable section
namespace Patterns.Relative
open Finset Conv Length

/-- A log-concave multiplier, extended by zero off the reference interval. -/
structure Row (m : ℕ) (a : Coeffs) : Prop where
  nn : ∀ i, 0 ≤ a i
  off : ∀ i, m < i → a i = 0
  cross : ∀ i j d, i ≤ j → a i * a (j+d) ≤ a (i+d) * a j

/-- Reference weights. Only positivity is needed for localization. -/
structure Base (m : ℕ) (f : Coeffs) : Prop where
  pos : ∀ i, i ≤ m → 0 < f i
  off : ∀ i, m < i → f i = 0

variable {m n : ℕ} {a b f g : Coeffs}

theorem Row.inside (ha : Row m a) {i : ℕ} (h : 0 < a i) : i ≤ m := by
  by_contra! hn
  exact (ha.off i hn).not_gt h

theorem Row.interval (ha : Row m a) : IntervalRow a := by
  intro i j k hij hjk hi hk
  have h := ha.cross i j (k-j) hij
  rw [Nat.add_sub_of_le hjk] at h
  exact pos_of_mul_pos_right ((mul_pos hi hk).trans_le h) (ha.nn _)

theorem Row.adj (ha : Row m a) (i : ℕ) : a i * a (i+2) ≤ a (i+1)^2 := by
  simpa only [sq] using ha.cross i (i+1) 1 (by omega)

theorem of_adj (hn : ∀ i, 0 ≤ a i) (ho : ∀ i, m < i → a i = 0)
    (hi : IntervalRow a) (hc : ∀ i, a i*a (i+2) ≤ a (i+1)^2) : Row m a := by
  -- Shift the origin to reuse the positive-length criterion.
  let u : Coeffs := fun i => Nat.casesOn (motive := fun _ => ℝ) i 0 a
  have hz : u 0 = 0 := rfl
  have hs (i : ℕ) : u (i+1) = a i := rfl
  have hu : Kernel u := by
    apply kernel_of_adjacent hz
    · rintro (_|i)
      · exact le_rfl
      · exact hn i
    · rintro (_|i) (_|j) (_|k) h₁ h₂ h₃ h₄ <;> simp only [hz,hs,lt_self_iff_false] at *
      all_goals first | contradiction | omega | exact hi (by omega) (by omega) h₃ h₄
    · rintro (_|i)
      · rw [hz,zero_mul]; exact sq_nonneg _
      · exact hc i
  refine ⟨hn,ho,fun i j d hij => ?_⟩
  simpa only [add_right_comm _ 1 d,hs] using hu.cross (i+1) (j+1) d (by omega)

theorem Base.nn (hf : Base m f) (i : ℕ) : 0 ≤ f i := by
  rcases le_or_gt i m with h|h
  · exact (hf.pos i h).le
  · exact (hf.off i h).symm.le

theorem Base.weight (hf : Base m f) (ha : Row m a) (i : ℕ) :
    0 < (f*a) i ↔ 0 < a i := by
  refine ⟨fun h => pos_of_mul_pos_right h (hf.nn i),fun h => ?_⟩
  exact mul_pos (hf.pos _ (ha.inside h)) h

theorem Base.nonneg (hf : Base m f) (ha : Row m a) (i : ℕ) :
    0 ≤ (f*a) i := mul_nonneg (hf.nn _) (ha.nn _)

theorem Base.interval (hf : Base m f) (ha : Row m a) : IntervalRow (f*a) := by
  intro i j k hl hu hi hk
  exact (hf.weight ha j).mpr (ha.interval hl hu ((hf.weight ha i).mp hi)
    ((hf.weight ha k).mp hk))

/-- Weighted convolution of the two multipliers. -/
def mix (f g a b : Coeffs) := convolve (f*a) (g*b)

theorem mix_comm (f g a b : Coeffs) : mix f g a b = mix g f b a :=
  Length.comm _ _

theorem mix_nn (hf : Base m f) (hg : Base n g) (ha : Row m a) (hb : Row n b) (k : ℕ) :
    0 ≤ mix f g a b k := convolve_nn (hf.nonneg ha) (hg.nonneg hb) _

theorem mix_interval (hf : Base m f) (hg : Base n g) (ha : Row m a) (hb : Row n b) :
    IntervalRow (mix f g a b) :=
  convolve_interval (hf.nonneg ha) (hg.nonneg hb) (hf.interval ha) (hg.interval hb)

theorem mix_pos_iff (hf : Base m f) (hg : Base n g) (ha : Row m a) (hb : Row n b)
    {k : ℕ} : 0 < mix f g a b k ↔ ∃ i j, i+j=k ∧ 0 < a i ∧ 0 < b j := by
  simp only [mix,convolve_pos_iff (hf.nonneg ha) (hg.nonneg hb),hf.weight ha,hg.weight hb]

theorem closed_rows (m : ℕ) : IsClosed {a | Row m a} := by
  have he : {a | Row m a} =
      {a : Coeffs | (∀ i, 0 ≤ a i) ∧ (∀ i, m < i → a i = 0) ∧
        (∀ i j d, i ≤ j → a i * a (j+d) ≤ a (i+d) * a j)} :=
    Set.ext fun _ => ⟨fun h => ⟨h.nn,h.off,h.cross⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  rw [he,Set.setOf_and,Set.setOf_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · rw [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) continuous_const
  · simp only [Set.setOf_forall]
    have c (i : ℕ) : Continuous fun a : Coeffs => a i := continuous_apply _
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun d =>
      isClosed_iInter fun _ => isClosed_le ((c i).mul (c (j+d))) ((c (i+d)).mul (c j))

theorem continuous_mix {X : Type*} [TopologicalSpace X] {F G A B : X → Coeffs}
    (hf : Continuous F) (hg : Continuous G) (ha : Continuous A) (hb : Continuous B) (k : ℕ) :
    Continuous fun x => mix (F x) (G x) (A x) (B x) k := by
  unfold mix convolve
  refine continuous_finset_sum _ fun i _ => ?_
  exact ((continuous_apply i).comp (hf.mul ha)).mul
    ((continuous_apply _).comp (hg.mul hb))

end Patterns.Relative
