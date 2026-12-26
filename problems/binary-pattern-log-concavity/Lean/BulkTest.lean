import Patterns.LocalDip
import Patterns.LocalApplications

/-! Boundary weights, a strict interior dip, and finite columns versus finite words. -/

open Patterns.Density Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.Joint
open Patterns.Weighted.LocalAxis Set Filter Topology

-- Equality in the length bound is safe for every positive radius.
example {x : ℝ} (hx : x ∈ Ioo 0 1) : 1 < profile 14 x 16 :=
  large_profile (by decide) hx.1 hx.2 (by norm_num) (by norm_num)

-- The split test can be stronger than the round bound 16*z ≤ (p+2)^2.
example {x : ℝ} (hx : x ∈ Ioo 0 1) : 1 < profile 15 x (37/2) := by
  by_contra! hd
  have hh := split_bound (p:=15) (r:=7) (s:=8) (by decide) (by decide)
    hx.1 hx.2 (by norm_num) hd
  norm_num at hh

-- At the first pattern length allowing a dip, a low minimum is attained.
example : let z := witness 14 (1/101)
    ∃ p ∈ candidates 1 z, ∃ x ∈ radii p z, profile p x z = bulk 1 z ∧ bulk 1 z < 1 := by
  intro z
  have hz : 0 < z := witness_pos (by decide) (by norm_num) (by norm_num)
  have hx : (1:ℝ)/101 ∈ Ioo 0 1 := ⟨by norm_num,by norm_num⟩
  have hl : bulk 1 z < 1 :=
    (bulk_le (p:=14) le_rfl hz (by decide) hx).trans_lt (long_profile le_rfl hx.1 le_rfl)
  obtain ⟨p,hp,x,hr,he⟩ := bulk_dip le_rfl hz hl
  exact ⟨p,hp,x,hr,he,hl⟩

-- All cutoffs share the guarantee on [1,16]. The sample may depend on P,K.
example {P K : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ K) :
    ∃ N, ∀ z ∈ Icc (1:ℝ) 16, sample P K N z := by
  apply uniform_sample hp hk isCompact_Icc (fun _ hz => zero_lt_one.trans_le hz.1)
  intro z hz
  apply separated_small hp K (zero_lt_one.trans_le hz.1)
  have hs := pow_le_pow_left₀ (show (0:ℝ) ≤ 16 by norm_num)
    (le_max_left 16 ((P:ℝ)+2)) 2
  linarith only [hs,hz.2]

example {P K : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hs : ScoreTail P K 16) (hl : PatternTail P K 16) :
    ∃ B, ∀ z ∈ Icc 1 (16:ℝ), IsLeast (reduced P K B z) (sInf (values P K z)) := by
  have he : (16:ℝ)*16 ≤ (max 16 ((P:ℝ)+2))^2 := by
    rw [← sq]
    exact pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _
  obtain ⟨B,hB⟩ := LocalAxis.rectangle hp hk (hs.small hp hk he) hl
  exact ⟨B,fun _ hz => ((hB _ hz).exact hp hk (zero_le_one.trans hz.1)).2⟩

-- Only score control and separation are used with the short-contact sign.
example {P K : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : P ≤ 55)
    (hl : LongAlternative P K) (hc : ShortPass P K)
    (hs : ∀ t ∈ valid P K, 1 < t → ScoreTail P K t)
    (hi : ∀ t ∈ valid P K, 1 < t → Improvement P K t) :
    AtMostTwo (valid P K) :=
  two_of_estimates hp hu hk hl hc hs hi
