import Patterns.AxisFlowStemWords

/-!
# Sharpness throughout the necessary interval

The reduction to width one leaves weights between one and
the third-score endpoint. The quartic bounds that endpoint
by 9/2, exactly the weight range of the remaining estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N P K : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

namespace Third

theorem index (hl : 2 ≤ K) (hu : K ≤ 3) : firstOddAtLeast K=3 := by
  unfold firstOddAtLeast
  split <;> omega

theorem strict (hl : 2 ≤ K) (hu : K ≤ 3) (hz : z ∈ cap 1 K)
    (hc : c.fits 1 K) (hi : 0 < c.row z c.k) : reference 1 K z < c.gap z := by
  by_contra! h
  obtain ⟨hp,hk,hw⟩ := only_one hl hu hz hc hi h
  have hs := hz.2
  rw [index hl hu] at hs
  have hf := ScoreThree.small_bound hz.1 ((ScoreThree.small_iff hz.1).mp hs)
  exact h.not_gt ((below hl hu hw.le).trans_lt (Stem.one hp hk hw.le hf hi))

theorem exact_cap (hl : 2 ≤ K) (hu : K ≤ 3) : valid 1 K = cap 1 K := by
  refine Set.Subset.antisymm (valid_subset_cap (by decide) (by omega)) ?_
  intro z hz
  exact (valid_iff (by decide) (by omega) hz.1).mpr fun _ hc hi =>
    (strict hl hu hz hc hi).le

theorem formula (hl : 2 ≤ K) (hu : K ≤ 3) (hz : z ∈ cap 1 K) :
    IsGLB (values 1 K z) (reference 1 K z) ∧ reference 1 K z ∉ values 1 K z := by
  have h : z ∈ valid 1 K := by rwa [exact_cap hl hu]
  refine ⟨h.2,?_⟩
  rintro ⟨c,hc,hi,he⟩
  exact (strict hl hu hz hc hi).ne he

theorem quartic (hl : 2 ≤ K) (hu : K ≤ 3) :
    valid 1 K={z | 0 ≤ z ∧ 0 ≤ ScoreThree.small z} := by
  rw [exact_cap hl hu,cap,index hl hu]
  ext z
  exact and_congr_right fun hz => ScoreThree.small_iff hz

end Third

end Patterns.Weighted.AxisFlow
