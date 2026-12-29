import Patterns.AxisFlowTipStrict

/-!
# The common endpoint for cutoffs two and three

The coefficient at the third score vanishes at a unique
positive root of the quartic. Its rational bracket has
width one billionth. Both validity sets include this root.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N P K : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

namespace Third

theorem root_eq (hw : 0 < z) :
    firstCoeff 1 3 z=0 ↔ ScoreThree.small z=0 := by
  rw [ScoreThree.first_one hw.le]
  have hd : (z+1)*(2*z+1)*(z^2+3*z+1) ≠ 0 := by positivity
  simp only [div_eq_zero_iff,hd,or_false]

theorem unique : ∃! w : ℝ, 0 < w ∧ ScoreThree.small w=0 := by
  obtain ⟨w,⟨hw,he⟩,hu⟩ := (Axis.root_iff (show 1 ≤ 1 by decide)
    (show 1 ≤ 3 by decide)).mpr (by decide)
  exact ⟨w,⟨hw,(root_eq hw).mp he⟩,fun v hv => hu v ⟨hv.1,(root_eq hv.1).mpr hv.2⟩⟩

theorem locate (hw : 0 < z) (he : ScoreThree.small z=0) :
    4413436023/1000000000 < z ∧ z < 4413436024/1000000000 := by
  have hs {z' : ℝ} (hz' : 0 ≤ z') := coeff_sign (by decide) (by decide) hw ((root_eq hw).mpr he) hz'
  constructor
  · apply (hs (z':=4413436023/1000000000) (by norm_num)).1.mp
    rw [ScoreThree.first_one (by norm_num)]
    norm_num [ScoreThree.small]
  apply (hs (z':=4413436024/1000000000) (by norm_num)).2.mp
  rw [ScoreThree.first_one (by norm_num)]
  norm_num [ScoreThree.small]

theorem interval (hl : 2 ≤ K) (hu : K ≤ 3) (hw : 0 < z)
    (he : ScoreThree.small z=0) : valid 1 K=Set.Icc 0 z := by
  rw [exact_cap hl hu]
  apply Axis.cap_eq (by decide) (by omega) hw
  rw [index hl hu]
  exact (root_eq hw).mpr he

theorem common :
    ∃! w : ℝ, 0 < w ∧ ScoreThree.small w=0 ∧
      valid 1 2=Set.Icc 0 w ∧ valid 1 3=Set.Icc 0 w := by
  obtain ⟨w,⟨hw,he⟩,hu⟩ := unique
  exact ⟨w,⟨hw,he,interval (by decide) (by decide) hw he,
    interval (by decide) (by decide) hw he⟩,fun v hv => hu v ⟨hv.1,hv.2.1⟩⟩

theorem shape (hl : 2 ≤ K) (hu : K ≤ 3) : AtMostTwo (valid 1 K) := by
  obtain ⟨w,⟨hw,he⟩,_⟩ := unique
  exact .inl (.inr ⟨w,by linarith only [(locate hw he).1],interval hl hu hw he⟩)

end Third

end Patterns.Weighted.AxisFlow
