import Patterns.FifthOptimal
import Patterns.FifthLengths
import Patterns.FifthLocal
import Patterns.FifthConstant
import Patterns.FifthAsymptotic
import Patterns.FifthWindow

/-! Minimal, critical and supercritical weights for score five. -/

open Topology Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.Fifth Filter Set

example : (35:ℝ) ∉ valid 2 4 :=
  failure (by norm_num) (.inl rfl) (by norm_num [septic])

example : (35:ℝ) ∉ valid 2 5 :=
  failure (by norm_num) (.inr rfl) (by norm_num [septic])

-- The bracket is strict, with width 10^(-17).
example : ∃ t ∈ Ioo (3440365248857920037/10^17) (3440365248857920038/10^17),
    septic t = 0 ∧ SoleRoot 2 5 t := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := root
  exact ⟨t,enclosure ht he,he,sole ht he⟩

-- The middle split is 1100. All lengths from any chosen N are allowed.
private def middle (t : ℝ) (ht : 0 ≤ t) : Family t :=
  ⟨true,true,1,1,by decide,t,ht,le_rfl⟩

example {t : ℝ} (ht : 0 < t) (he : septic t = 0) (N : ℕ) :
    let w := middle t ht.le
    let g := Low.oddGap 5 (t/2^2)
    IsGLB (tail w N) g ∧ g ∉ tail w N :=
  (tail_iff (middle t ht.le) rfl rfl rfl ht he N).mpr le_rfl

-- The near-edge positive comparison includes the short lengths where
-- the right neighbor vanishes.
example (n : ℕ) (hi : 0 < (middle (172/5) (by norm_num)).words n 5) :
    Low.oddGap 5 ((172/5)/2^2) < (middle (172/5) (by norm_num)).gap false n 5 := by
  apply strict _ rfl rfl rfl _ n hi
  norm_num [middle,septic]

example : ∀ᶠ n in atTop, 0 < (middle 35 (by norm_num)).words n 5 ∧
    (middle 35 (by norm_num)).gap false n 5 < Low.oddGap 5 (35/2^2) := by
  apply above _ rfl rfl rfl
  norm_num [middle,septic]

open Patterns.Weighted.Fifth.Steps

-- The minimum is over every supported length, with no finite search cutoff.
example : winners (middle 35 (by norm_num)) = {913} := at_35 _ rfl rfl rfl rfl

example : winners (middle 686 (by norm_num)) = {24} :=
  from_686 _ rfl rfl rfl le_rfl

example (i : ℕ) : winners (middle (switch i) (switch_spec i).1.le) = {i+24,i+25} :=
  tie _ rfl rfl rfl rfl

example {t : ℝ} (ht : 0 < t) (he : septic t = 0) :
    winners (middle t ht.le) = ∅ := Steps.none _ ht he rfl rfl rfl le_rfl

example {t : ℝ} (ht : 0 < t) (he : septic t = 0) (z : ℝ) :
    (∃! i, z ∈ band i) ↔ t < z := partition ht he

-- Independent check of the two adjacent signs around length 913.
example : G 35 901 < G 35 900 ∧ G 35 901 < G 35 902 := by
  norm_num [G,left,Fifth.center,right]

-- The first strict violation is not the minimizer.
example :
    let w := middle 35 (by norm_num)
    IsLeast {n | 0 < w.words n 5 ∧ w.gap false n 5 < Low.oddGap 5 (35/2^2)} 461 :=
  first_below (middle 35 (by norm_num)) rfl rfl rfl rfl

-- A billion-letter example does not require a search over lengths.
example : winners (middle (34403653/1000000) (by norm_num)) = {1039011070} :=
  length_1039011070 _ rfl rfl rfl rfl

example (i : ℕ) : ¬DifferentiableAt ℝ value (switch i) := corner i

example {t z : ℝ} (ht : 0 < t) (he : septic t = 0) (hz : t < z) :
    DifferentiableAt ℝ value z ↔ ∀ i, z ≠ switch i := value_diff_iff ht he hz

example {t : ℝ} (ht : 0 < t) (he : septic t = 0) (i : ℕ) :
    ⌈X (switch i)⌉₊ = i+12 := ceiling ht he (at_switch i)

example {t : ℝ} (ht : 0 < t) (he : septic t = 0) :
    ∃ c ∈ Ioo (53137186119469/10^11 : ℝ) (53137186119470/10^11),
      Tendsto (fun z => ((12+⌈X z⌉₊:ℕ):ℝ)*(z-t)) (𝓝[>] t) (𝓝 c) ∧
      Tendsto (fun i : ℕ => ((i:ℝ)+24)^2*(switch i-switch (i+1))) atTop (𝓝 c) :=
  ⟨speed t,speed_bracket ht he,integer_speed ht he,spacing ht he⟩

example : -3 < value 35 := uniform_lower (by norm_num) le_rfl

example (n : ℕ) (h : n ∈ winners (middle 35 (by norm_num))) : 913 ≤ n :=
  length_floor (middle 35 (by norm_num)) rfl rfl rfl le_rfl h

-- Only this cross-pattern test uses an assumption on the other columns.
example (h : OtherColumns 2 4 35 (by norm_num)) :
    IsLeast (values 2 4 35) (value 35) := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := root
  have hi : (35:ℝ) ∈ band (888+1) := by
    rw [band_succ]
    exact ⟨(around_35.2.2.trans (by norm_num)).le,lt_trans (by norm_num) around_35.1.1⟩
  exact (exceptional (.inl rfl) (by norm_num) ht he hi h).1
