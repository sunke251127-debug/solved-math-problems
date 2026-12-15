import Patterns.ConvDownWords
import Patterns.ConvDownLimit

/-! The first odd score whose limiting gap falls below one is seven.
These statements start from the two literal word counts. -/

noncomputable section
open Filter Topology
namespace Patterns.Conv.TwoDown

theorem match_unit (x y : Bool) : Match (family x) (family y) := by
  exact ⟨rfl,rfl,rfl,rfl,by cases x <;> cases y <;> rfl,rfl,by change (0:ℝ) < 1; norm_num⟩

private theorem seven_value (x : Bool) :
    gapLimit 0 (refMass (family x)) 7 = 6486985/6487209 := by
  have hm : (family x).model.p = 1 := by cases x <;> norm_num [Weighted.Family.model, family]
  have hz : (family x).model.z = 1 := rfl
  have hb : (family x).model.boundary = 1 := by simp [Weighted.Family.model,family]
  norm_num [gapLimit, turan, refMass, squareMass, massProduct,
    Finset.sum_range_succ, Weighted.mass, hm, hz, hb, Nat.choose]

theorem seven_limit (x y : Bool) :
    Tendsto (fun n => gap 0 (words x y n) 7) atTop (𝓝 (6486985/6487209)) := by
  rw [← seven_value x]
  exact (match_unit x y).limit 7 (by decide)

theorem odd_iff (x y : Bool) (j : ℕ) :
    (∀ᶠ n in atTop, 0 < words x y n (2*j+1) ∧ gap 0 (words x y n) (2*j+1) < 1) ↔
      7 ≤ 2*j+1 := by
  have hm := match_unit x y
  constructor
  · intro h
    obtain ⟨n,hn,hs,hlt⟩ := ((eventually_ge_atTop 1).and h).exists
    by_contra! he
    exact (lt_asymm (small_odd x y n (2*j+1) hn (by omega) hs) hlt)
  · intro h
    have hs : under (family x) (family y) (2*3+1) := by
      filter_upwards [eventually_ge_atTop 246127] with n hn
      have e := seven x y n (by omega)
      exact ⟨e.1,e.2.2.mpr hn⟩
    rcases (show 3 ≤ j by omega).eq_or_lt with he|he
    · subst j
      exact hs
    apply hm.after he
    by_contra! ht
    have hu := hm.over_of_neg (2*3+1) (by decide) ht
    obtain ⟨n,hn,hg⟩ := (Filter.Eventually.and hs hu).exists
    exact lt_asymm hn.2 hg.2

end Patterns.Conv.TwoDown
