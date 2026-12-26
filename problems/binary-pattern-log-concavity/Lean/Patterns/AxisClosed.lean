import Patterns.AxisWords

/-!
# Closedness at arbitrary activities

The support of a score can shrink at zero. We impose no gap constraint
where its denominator vanishes. The strict failure set is open relative
to the nonnegative axis because its witness has a positive denominator.
-/

noncomputable section
namespace Patterns.Weighted.Axis
open Set Filter Topology Switch Low

private theorem sum_continuous (n : ℕ) (f : List Bool → ℝ → ℝ)
    (h : ∀ w, Continuous (f w)) :
    Continuous (fun z => sumWords n (fun w => f w z)) := by
  induction n generalizing f with
  | zero => exact h []
  | succ n ih =>
    exact ih (fun w z => f (false::w) z + f (true::w) z) (fun _ => (h _).add (h _))

private theorem sum_positive (n : ℕ) (f g : List Bool → ℝ)
    (h : ∀ w, 0 ≤ f w ∧ 0 ≤ g w ∧ (0 < f w → 0 < g w)) :
    0 ≤ sumWords n f ∧ 0 ≤ sumWords n g ∧ (0 < sumWords n f → 0 < sumWords n g) := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    apply ih (fun w => f (false::w) + f (true::w)) (fun w => g (false::w) + g (true::w))
    intro w
    obtain ⟨a,b,c⟩ := h (false::w)
    obtain ⟨d,e,i⟩ := h (true::w)
    refine ⟨add_nonneg a d, add_nonneg b e, ?_⟩
    intro ht
    rcases a.eq_or_lt with r|r
    · rw [← r,zero_add] at ht
      exact add_pos_of_nonneg_of_pos b (i ht)
    · exact add_pos_of_pos_of_nonneg (c r) e

namespace Center

variable (c : Center) {z w : ℝ}

theorem continuous_row (i : ℕ) : Continuous (fun z => c.row z i) := by
  unfold row
  cases c.n with
  | zero => exact continuous_const
  | succ n =>
    simp only [count]
    apply sum_continuous n
    intro p
    unfold mark
    split <;> first | exact continuous_const | exact continuous_id.pow _

/-- Every word that contributes at a nonnegative activity contributes
at every positive activity. The converse holds away from zero. -/
theorem row_transfer (i : ℕ) (hz : 0 ≤ z) (hw : 0 < w) :
    0 ≤ c.row z i ∧ (0 < c.row z i → 0 < c.row w i) := by
  unfold row
  cases c.n with
  | zero => simp [count]
  | succ n =>
    have h (a b : ℕ) : 0 ≤ mark z i a b ∧ 0 ≤ mark w i a b ∧
        (0 < mark z i a b → 0 < mark w i a b) := by
      unfold mark
      split
      · exact ⟨by positivity,by positivity, fun _ => by positivity⟩
      · simp
    simp only [count]
    constructor
    · exact (sum_positive _ _ _ (fun _ => h _ _)).1
    · exact (sum_positive _ _ _ (fun _ => h _ _)).2.2

theorem row_nonneg (i : ℕ) (hz : 0 ≤ z) : 0 ≤ c.row z i :=
  (c.row_transfer i hz one_pos).1

theorem support_fixed (hz : 0 ≤ z) (hp : 2 ≤ c.p) (k : ℕ) :
    0 < c.row z k ↔ 2*k + (if c.base then 1 else 0) ≤ c.n := by
  let w : Family := ⟨c.base,c.start,c.a,c.b,c.hp,1,zero_le_one,le_rfl⟩
  have h := (LongRow.words_support w hp c.n k c.hn).2
  refine ⟨fun hc => h.mp ((c.row_transfer k hz one_pos).2 hc), ?_⟩
  intro h₀
  rcases hz.eq_or_lt with rfl|hz'
  · let v : Family := ⟨c.base,c.start,c.a,c.b,c.hp,0,le_rfl,zero_le_one⟩
    exact (LongRow.words_support v hp c.n k c.hn).2.mpr h₀
  exact (c.row_transfer k zero_le_one hz').2 (h.mpr h₀)

theorem gap_continuousAt (hc : 0 < c.row z c.k) : ContinuousAt c.gap z := by
  exact continuousAt_const.mul (continuousAt_const.sub (((c.continuous_row _).continuousAt.mul
    (c.continuous_row _).continuousAt).div
      ((c.continuous_row _).continuousAt.pow 2) (sq_pos_of_pos hc).ne'))

end Center

private theorem pol_cont (k : ℕ) : Continuous (fun t => pol t k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 => simp [pol, continuous_const]
    | i+2 =>
      simp only [pol]
      exact (ih (i+1) (by omega)).add (continuous_id.mul (ih i (by omega)))

theorem reference_continuousAt (P K : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ContinuousAt (reference P K) z := by
  let j := firstOddAtLeast K
  have hc : Continuous (fun t : ℝ => t/(P:ℝ)^2) := continuous_id.div_const _
  have hm : ContinuousAt (fun t : ℝ => pol (t/(P:ℝ)^2) j) z :=
    ((pol_cont j).comp hc).continuousAt
  have hd := sq_pos_of_pos (pol_pos (show 0 ≤ z/(P:ℝ)^2 by positivity) j)
  have hl : ContinuousAt (fun t : ℝ => loss j (t/(P:ℝ)^2)) z :=
    (hc.continuousAt.pow j).div (hm.pow 2) hd.ne'
  exact continuousAt_const.min (continuousAt_const.mul
    (continuousAt_const.sub (continuousAt_const.mul hl)))

variable {P K : ℕ} {z : ℝ}

/-- Any strict failure persists with the very same finite witness. -/
theorem witness_open (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (hf : z ∉ valid P K) :
    ∃ c : Center, c.fits P K ∧ ∀ᶠ t in 𝓝 z, 0 < c.row t c.k ∧
      c.gap t < reference P K t := by
  obtain ⟨c,hc,hi,hg⟩ := (failure_iff hp hk hz).mp hf
  exact ⟨c,hc,((c.continuous_row _).continuousAt.eventually (lt_mem_nhds hi)).and
    ((c.gap_continuousAt hi).eventually_lt (reference_continuousAt P K hz) hg)⟩

theorem valid_closed (hp : 1 ≤ P) (hk : 1 ≤ K) : IsClosed (valid P K) := by
  refine isClosed_iff_frequently.mpr ?_
  intro z h
  have hz : z ∈ Ici (0:ℝ) :=
    isClosed_iff_frequently.mp isClosed_Ici z (h.mono (fun _ hx => hx.1))
  by_contra hf
  obtain ⟨c,hc,he⟩ := witness_open hp hk hz hf
  obtain ⟨w,hw,hi,hg⟩ := (h.and_eventually he).exists
  exact hg.not_ge ((valid_iff hp hk hw.1).mp hw c hc hi)

end Patterns.Weighted.Axis
