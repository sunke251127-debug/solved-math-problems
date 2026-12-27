import Patterns.HermiteRateSharp

/-!
# Characterizing sequences approaching the sharp bound

The index can vary at each step. A uniform gap forces it into the
short list. For any fixed positive distance from zero, the same
decreasing majorants still keep each possible index below its peak.
-/

noncomputable section
namespace Patterns.Weighted.HermiteRate
open Filter Topology Set

variable {e : Bool} {r m : ℕ} {a b : ℝ} {M : ℕ → ℕ} {A : ℕ → ℝ}

theorem top_small (h : top e r) : r ≤ 3 := by
  cases e
  · change r=0 ∨ r=1 at h
    omega
  exact (show r=3 from h).le

theorem special_small (h : special e m) : m ≤ 10 := by
  cases e
  · change m=3 ∨ m=5 at h
    omega
  exact (show m=10 from h).le

theorem below_at (e : Bool) (r : ℕ) (hb : 0 < b) :
    majorant e r b < peak e := by
  have h := decreases e r le_rfl hb
  rw [majorant_zero] at h
  exact h.trans_le (best e r)

theorem closeness (e : Bool) (r : ℕ) (hb : 0 < b)
    (ha : 0 < a) (h : majorant e r b < loss e (index e r) a) : a < b := by
  rw [cancel e r ha.ne'] at h
  have hl := h.trans_le (majorizes e r ha.le)
  rcases lt_trichotomy a b with he|rfl|he
  · exact he
  · exact (lt_irrefl _ hl).elim
  exact (hl.asymm (decreases e r hb.le he)).elim

theorem necessary (hm : ∀ i, 3 ≤ M i) (ha : ∀ i, 0 < A i)
    (h : Tendsto (fun i => loss e (M i) (A i)) atTop (𝓝 (peak e))) :
    (∀ᶠ i in atTop, special e (M i)) ∧ Tendsto A atTop (𝓝[>] 0) := by
  have hs : ∀ᶠ i in atTop, special e (M i) := by
    filter_upwards [h.eventually_const_lt (gap e).2] with i hi
    by_contra hh
    exact hi.asymm (outside (hm i) (ha i) hh)
  refine ⟨hs,tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.2 ⟨?_,?_⟩,Eventually.of_forall ha⟩⟩
  · exact fun _ hu => Eventually.of_forall fun i => hu.trans (ha i)
  intro b hb
  have hh : ∀ᶠ i in atTop, ∀ r ∈ Iic 3, majorant e r b < loss e (M i) (A i) :=
    (eventually_all_finite (finite_Iic 3)).mpr fun r _ =>
      h.eventually_const_lt (below_at e r hb)
  filter_upwards [hs,hh] with i hi hu
  obtain ⟨r,hr,he⟩ := special_iff.mp hi
  have hx := hu r (top_small hr)
  rw [he] at hx
  exact closeness e r hb (ha i) hx

theorem sufficient (hm : ∀ i, 3 ≤ M i) (ha : ∀ i, 0 < A i)
    (hs : ∀ᶠ i in atTop, special e (M i)) (hh : Tendsto A atTop (𝓝[>] 0)) :
    Tendsto (fun i => loss e (M i) (A i)) atTop (𝓝 (peak e)) := by
  refine tendsto_order.2 ⟨?_,fun _ h => Eventually.of_forall
    fun i => (strict e (hm i) (ha i)).trans h⟩
  intro b hb
  have ht : ∀ᶠ i in atTop, ∀ m ∈ Iic 10, special e m → b < loss e m (A i) := by
    apply (eventually_all_finite (finite_Iic 10)).mpr
    intro m _
    by_cases h : special e m
    · exact (hh.eventually ((special_limit h).eventually_const_lt hb)).mono fun _ hi _ => hi
    exact Eventually.of_forall fun _ hi => (h hi).elim
  filter_upwards [ht,hs] with i h hi
  exact h _ (special_small hi) hi

theorem optimal_iff (hm : ∀ i, 3 ≤ M i) (ha : ∀ i, 0 < A i) :
    Tendsto (fun i => loss e (M i) (A i)) atTop (𝓝 (peak e)) ↔
      (∀ᶠ i in atTop, special e (M i)) ∧ Tendsto A atTop (𝓝[>] 0) :=
  ⟨necessary hm ha,fun h => sufficient hm ha h.1 h.2⟩

end Patterns.Weighted.HermiteRate
