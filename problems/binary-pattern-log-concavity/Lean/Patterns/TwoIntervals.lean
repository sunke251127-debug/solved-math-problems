import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
A finite-family test for recovery of a lower envelope. The analytic input
is required only at a point where every candidate passes and some candidate
meets the reference. No restriction is imposed on switches below it.
See the critical-function notes for the separate estimates on word counts.
-/

namespace Patterns.TwoIntervals

open Set Filter Topology

variable {ι : Type*}

/-- Every gap is nonnegative. The gaps are candidate values minus the reference. -/
def safe (f : ι → ℝ → ℝ) : Set ℝ := {x | ∀ i, 0 ≤ f i x}

/-- A finite reduction permits a different derivative for every active row. -/
def crossing (f : ι → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ safe f ∩ Ico a b, ∀ i, f i x = 0 → ∃ d : ℝ, HasDerivAt (f i) d x ∧ 0 < d

theorem isClosed_safe {f : ι → ℝ → ℝ} (hc : ∀ i, Continuous (f i)) :
    IsClosed (safe f) := by
  rw [show safe f = ⋂ i, {x | 0 ≤ f i x} from by ext; simp [safe]]
  exact isClosed_iInter fun i => isClosed_le continuous_const (hc i)

private theorem right_of_zero {g : ℝ → ℝ} {x d : ℝ}
    (hz : g x = 0) (hd : HasDerivAt g d x) (hp : 0 < d) :
    ∀ᶠ y in 𝓝[>] x, 0 ≤ g y := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [h.eventually (lt_mem_nhds hp), self_mem_nhdsWithin] with y hy hyx
  change 0 < slope g x y at hy
  rw [slope_def_field, hz, sub_zero] at hy
  exact ((div_pos_iff_of_pos_right (sub_pos.mpr (show x < y from hyx))).mp hy).le

/-- Comparison with the tangent intercept of a differentiable reference. -/
theorem crossing_of_intercept {G : ι → ℝ → ℝ} {D : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a)
    (h : ∀ x ∈ safe (fun i y => G i y - D y) ∩ Ico a b, ∀ i, G i x = D x →
      ∃ g d : ℝ, HasDerivAt (G i) g x ∧ HasDerivAt D d x ∧
        G i x - x*g < D x - x*d) :
    crossing (fun i y => G i y - D y) a b := by
  intro x hx i hi
  have he : G i x = D x := sub_eq_zero.mp hi
  obtain ⟨g, d, hg, hd, hlt⟩ := h x hx i he
  rw [he] at hlt
  exact ⟨g - d, hg.sub hd, sub_pos.mpr (lt_of_mul_lt_mul_left
    (show x*d < x*g by linarith) (ha.le.trans hx.2.1))⟩

/-- Rightward propagation. Finiteness is used only to intersect the right
neighborhoods furnished by the separate rows. -/
theorem stays_safe [Finite ι] {f : ι → ℝ → ℝ} {a b c : ℝ}
    (hc : ∀ i, Continuous (f i)) (ht : crossing f a b)
    (hac : a ≤ c) (hcs : c ∈ safe f) : Icc c b ⊆ safe f := by
  apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    ((isClosed_safe hc).inter isClosed_Icc) hcs
  intro x hx
  change ∀ᶠ y in 𝓝[>] x, ∀ i, 0 ≤ f i y
  apply eventually_all.mpr
  intro i
  rcases (show 0 ≤ f i x from hx.1 i).eq_or_lt with hi | hi
  · obtain ⟨d, hd, hp⟩ := ht x ⟨hx.1, hac.trans hx.2.1, hx.2.2⟩ i hi.symm
    exact right_of_zero hi.symm hd hp
  · have ho := ((hc i).continuousAt (x := x)).eventually (lt_mem_nhds hi)
    exact (ho.filter_mono nhdsWithin_le_nhds).mono fun _ hy => le_of_lt hy

/-- If the formula fails at the left end and is safe at the right end, the
first safe point exists and the safe part of this window is a closed suffix. -/
theorem recovery_interval [Finite ι] {f : ι → ℝ → ℝ} {a b : ℝ}
    (hc : ∀ i, Continuous (f i)) (ht : crossing f a b)
    (hab : a ≤ b) (hfa : a ∉ safe f) (hsb : b ∈ safe f) :
    ∃ v ∈ Ioc a b, safe f ∩ Icc a b = Icc v b := by
  obtain ⟨v, hv⟩ := (isCompact_Icc.inter_right (isClosed_safe hc)).exists_isLeast
    (show (Icc a b ∩ safe f).Nonempty from ⟨b, ⟨hab, le_rfl⟩, hsb⟩)
  have hva := hv.1.1.1
  have hvb := hv.1.1.2
  have hvs := hv.1.2
  refine ⟨v, ⟨hva.lt_of_ne ?_, hvb⟩, Subset.antisymm ?_ ?_⟩
  · rintro rfl
    exact hfa hvs
  · exact fun x hx => ⟨hv.2 ⟨hx.2, hx.1⟩, hx.2.2⟩
  · exact fun x hx => ⟨stays_safe hc ht hva hvs hx, hva.trans hx.1, hx.2⟩

/-- A prefix theorem, a finite recovery test and a safe tail imply the exact
global shape. The full set may be defined by infinitely many original rows. -/
theorem two_intervals [Finite ι] {f : ι → ℝ → ℝ} {S : Set ℝ} {u a b : ℝ}
    (hu : 0 < u) (hua : u < a) (hab : a ≤ b)
    (hne : S ⊆ Ici 0) (hfirst : S ∩ Icc 0 a = Icc 0 u)
    (hmid : S ∩ Icc a b = safe f ∩ Icc a b) (hlast : Ici b ⊆ S)
    (hc : ∀ i, Continuous (f i)) (ht : crossing f a b) :
    ∃ v ∈ Ioc a b, S = Icc 0 u ∪ Ici v := by
  have haf : a ∉ safe f := by
    intro he
    have hs : a ∈ S ∩ Icc a b := hmid.symm ▸
      (show a ∈ safe f ∩ Icc a b from ⟨he, le_rfl, hab⟩)
    have ha : a ∈ Icc 0 u := hfirst ▸
      (show a ∈ S ∩ Icc 0 a from ⟨hs.1, hu.le.trans hua.le, le_rfl⟩)
    exact hua.not_ge ha.2
  have hbs : b ∈ safe f := by
    have hs : b ∈ S ∩ Icc a b := ⟨hlast (show b ∈ Ici b from mem_Ici.mpr le_rfl), hab, le_rfl⟩
    rw [hmid] at hs
    exact hs.1
  obtain ⟨v, hv, hr⟩ := recovery_interval hc ht hab haf hbs
  have hmiddle := hmid.trans hr
  refine ⟨v, hv, Subset.antisymm ?_ ?_⟩
  · intro x hx
    rcases le_total x a with h | h
    · left
      rw [← hfirst]
      exact ⟨hx, hne hx, h⟩
    · right
      rcases le_total x b with hb | hb
      · have hs : x ∈ S ∩ Icc a b := ⟨hx, h, hb⟩
        rw [hmiddle] at hs
        exact hs.1
      · exact hv.2.trans hb
  · rintro x (hx | hx)
    · rw [← hfirst] at hx
      exact hx.1
    · rcases le_total x b with h | h
      · have hs : x ∈ Icc v b := ⟨hx, h⟩
        rw [← hmiddle] at hs
        exact hs.1
      · exact hlast h

/-- A uniform high-cutoff theorem plus eventual validity at each fixed
cutoff leaves only finitely many exceptional positive integer pairs. -/
theorem finite_exceptions {good : ℕ → ℕ → Prop} {k₀ : ℕ}
    (high : ∀ p k, 0 < p → 0 < k → k₀ ≤ k → good p k)
    (fixed : ∀ k, 0 < k → ∃ m : ℕ, ∀ p, 0 < p → m ≤ p → good p k) :
    {q : ℕ × ℕ | 0 < q.1 ∧ 0 < q.2 ∧ ¬good q.1 q.2}.Finite := by
  classical
  have h : ∀ k, ∃ m : ℕ, ∀ p, 0 < p → 0 < k → m ≤ p → good p k := by
    intro k
    by_cases hk : 0 < k
    · obtain ⟨m, hm⟩ := fixed k hk
      exact ⟨m, fun p hp _ hmp => hm p hp hmp⟩
    · exact ⟨0, fun _ _ hpos _ => (hk hpos).elim⟩
  choose M hM using h
  let F := Finset.range k₀
  refine ((Finset.range (F.sup M)).finite_toSet.prod F.finite_toSet).subset ?_
  rintro ⟨p, k⟩ ⟨hp, hk, hno⟩
  have hk' : k ∈ F := Finset.mem_range.mpr
    (lt_of_not_ge fun hle => hno (high p k hp hk hle))
  have hp' : p < M k := lt_of_not_ge fun hle => hno (hM k p hp hk hle)
  exact ⟨Finset.mem_range.mpr (hp'.trans_le (Finset.le_sup hk')), hk'⟩

/-- An absolute finite bound follows even when the cutoffs in the hypotheses
are not numerically specified. The input b counts the components for a pair. -/
theorem uniform_bound {b : ℕ → ℕ → ℕ} {k₀ : ℕ}
    (high : ∀ p k, 0 < p → 0 < k → k₀ ≤ k → b p k ≤ 2)
    (fixed : ∀ k, 0 < k → ∃ m : ℕ, ∀ p, 0 < p → m ≤ p → b p k ≤ 2) :
    ∃ B : ℕ, ∀ p k, 0 < p → 0 < k → b p k ≤ B := by
  classical
  have h := finite_exceptions (good := fun p k => b p k ≤ 2) high fixed
  let g : ℕ × ℕ → ℕ := fun q => b q.1 q.2
  refine ⟨max 2 (h.toFinset.sup g), ?_⟩
  intro p k hp hk
  by_cases hle : b p k ≤ 2
  · exact le_max_of_le_left hle
  · have hm : (p, k) ∈ h.toFinset := h.mem_toFinset.mpr ⟨hp, hk, hle⟩
    exact le_max_of_le_right (Finset.le_sup (f := g) hm)

end Patterns.TwoIntervals
