import Patterns.Words
import Patterns.Diagonal
import Patterns.Newton
import Patterns.Cassini
import Patterns.Quantitative
import Patterns.Optimal
import Patterns.CutoffExtremizers
import Patterns.TwoRunReduction
import Patterns.Multiple
import Patterns.WeightedThree
import Patterns.NestedReduction
import Patterns.ConvPattern
import Patterns.ConvWitness
import Patterns.ConvDownUnit
import Patterns.ConvPowerRange
import Patterns.ConvJohnson
import Patterns.TwoIntervals
import Patterns.AxisRecovery
import Patterns.AxisTable
import Patterns.FifthOptimal
import Patterns.FifthLengths
import Patterns.FifthLocal
import Patterns.FifthConstant
import Patterns.FifthAsymptotic
import Patterns.FifthWindow
import Patterns.JointExamples
import Patterns.ContactMinimal
import Patterns.ContactNearby
import Patterns.ContactField
import Patterns.ContactSwitch
import Patterns.TurningAlgebraic
import Patterns.TurningCertified
import Patterns.TurningAll
import Patterns.TurningCount
import Patterns.TurningSharp
import Patterns.LocalApplications
import Patterns.LocalCount
import Patterns.LocalDip
import Patterns.BulkAxis
import Patterns.PeakWindow
import Patterns.LongPatternFull
import Patterns.FiniteAxisPositions
import Patterns.ScoreTwoOptimal
import Patterns.ScoreThreeSamples
import Patterns.ThirdExamples
import Patterns.IntegerSearchField
import Patterns.UniformCount
import Patterns.RayGlobal
import Patterns.RayDetect
import Patterns.SlopeExceptions
import Patterns.RatioDichotomy
import Patterns.SpaceDecision
import Patterns.RecoveryTransfer
import Patterns.PermanentSharp
import Patterns.ChampionGlobal
import Patterns.ThreeBitAll
import Patterns.ThreeBitRestricted
import Patterns.CoverAll
import Patterns.CriticalOrderCounts
import Patterns.CriticalOrderLocal
import Patterns.FiniteAxisFifteen
import Patterns.WeightedThreeRows
import Patterns.WeightedMixtures
import Patterns.SwitchStable
import Patterns.ZeroMoving
import Patterns.IVGlobal
import Patterns.TiltJumps
import Patterns.FibTrace
import Patterns.LongJumps
import Patterns.RunOriginal
import Patterns.RunRate
import Patterns.FirstClass
import Patterns.FirstOriginal
import Patterns.WindowAll
import Patterns.OpenEscape
import Patterns.OpenExample
import Patterns.LengthSharp
import Patterns.LengthDirection
import Patterns.LengthFailure
import Patterns.AvoidLiteral
import Patterns.TiltPowers
import Patterns.TiltNecessity
import Patterns.BesselPair
import Patterns.ParityRate
import Patterns.ParityExamples
import Patterns.FourOriginal
import Patterns.FourClass
import Patterns.DimerLiteral
import Patterns.DimerThird
import Patterns.StripOriginal
import Patterns.StripBox
import Patterns.StripEquality
import Patterns.ResAvoid
import Patterns.WideSigns
import Patterns.DensitySharp
import Patterns.HermiteSharp
import Patterns.HermiteRateSequences
import Patterns.ExcessTransfer
import Patterns.ExcessUnbounded
import Patterns.DimerSignAll
import Patterns.SmallSignAll
import Patterns.FixedRateAll
import Patterns.ManyRootsAll
import Patterns.AxisBandAll
import Patterns.AxisPressureAll
import Patterns.AxisFlowAll


import Patterns.EnvelopeSwitch
import Patterns.EnvelopeUnit
import Patterns.LowThird
import Patterns.LowTail
import Patterns.EndpointTail
import Patterns.EndpointInsertion
import Patterns.EventualReversal

namespace Patterns

/-- The statistic counts overlapping occurrences of 10 and 011 in length-n words ending in 1. -/
theorem wordCount_pos_iff (n k : ℕ) (hn : 1 ≤ n) :
    0 < wordCount n k ↔ k ≤ (2*n-2)/3 := by
  rw [wordCount_eq_M n k hn, diagonal_pos_iff]
  omega

/-- Strict log-concavity at every interior index of the positive support. -/
theorem wordCount_strict_log_concave (n k : ℕ) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hi : k < (2*n-2)/3) :
    wordCount n (k-1) * wordCount n (k+1) < wordCount n k ^ 2 := by
  have htop : 3*(k+1)+2 ≤ 2*n := by omega
  rw [wordCount_eq_M n (k-1) hn, wordCount_eq_M n (k+1) hn,
      wordCount_eq_M n k hn, show k-1+2=k+1 by omega]
  apply diagonal_of_bounds n k hk htop
  · exact M_newton n (k+2) k (by omega) hk (by omega)
  · intro h heq
    exact Cassini.even_bound n h k (by omega) (by omega)
  · intro h heq hh
    exact Cassini.odd_bound n h k hh (by omega)

/-- Log-concavity of the entire zero-padded row, including the upper tail. -/
theorem wordCount_log_concave (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    wordCount n (k-1) * wordCount n (k+1) ≤ wordCount n k ^ 2 := by
  by_cases hi : k < (2*n-2)/3
  · exact (wordCount_strict_log_concave n k hn hk hi).le
  · have h : wordCount n (k+1) = 0 := by
      by_contra hne
      have := (wordCount_pos_iff n (k+1) hn).mp (Nat.pos_of_ne_zero hne)
      omega
    simp [h]

/-- In the zero-padded row, strictness holds precisely at positive indices in the support. -/
theorem wordCount_strict_log_concave_iff (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    wordCount n (k-1) * wordCount n (k+1) < wordCount n k ^ 2 ↔ k ≤ (2*n-2)/3 := by
  constructor
  · intro h
    apply (wordCount_pos_iff n k hn).mp
    by_contra! hz
    have hzero : wordCount n k = 0 := by omega
    simp [hzero] at h
  · intro h
    by_cases hi : k < (2*n-2)/3
    · exact wordCount_strict_log_concave n k hn hk hi
    · have hnext : wordCount n (k+1) = 0 := by
        by_contra hne
        have := (wordCount_pos_iff n (k+1) hn).mp (Nat.pos_of_ne_zero hne)
        omega
      rw [hnext, Nat.mul_zero]
      exact Nat.pow_pos ((wordCount_pos_iff n k hn).mpr h)

/-- Equality in the log-concavity inequality occurs exactly beyond the positive support. -/
theorem wordCount_log_concave_eq_iff (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    wordCount n (k-1) * wordCount n (k+1) = wordCount n k ^ 2 ↔ (2*n-2)/3 < k := by
  have hle := wordCount_log_concave n k hn hk
  have hlt := wordCount_strict_log_concave_iff n k hn hk
  omega

/-- Uniform quantitative log-concavity up to and including the last positive coefficient. -/
theorem wordCount_quantitative_log_concave (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hi : k ≤ (2*n-2)/3) :
    3*(k+1)*(wordCount n (k-1)*wordCount n (k+1)) < (3*k+1)*wordCount n k^2 := by
  by_cases hint : k < (2*n-2)/3
  · rw [wordCount_eq_M n (k-1) hn, wordCount_eq_M n (k+1) hn,
        wordCount_eq_M n k hn, show k-1+2=k+1 by omega]
    exact diagonal_quantitative n k hk (by omega)
  · have hnext : wordCount n (k+1) = 0 := by
      by_contra hne
      have := (wordCount_pos_iff n (k+1) hn).mp (Nat.pos_of_ne_zero hne)
      omega
    simp only [hnext, Nat.mul_zero]
    exact Nat.mul_pos (by omega) (Nat.pow_pos ((wordCount_pos_iff n k hn).mpr hi))

end Patterns
