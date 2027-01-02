import Patterns.CoverBoxes

/-!
# The value of each bounded score band

The greatest lower bound exists at every nonnegative weight.
For a fixed positive weight, a strict lower bound for a whole
column persists throughout a neighborhood. This includes all
finite lengths, even those with zero middle count.
-/

noncomputable section
namespace Patterns.Weighted.Cover
open Axis Joint LongPattern Filter Topology Set

variable {P K J : ℕ} {z t a : ℝ} {c : Center}

def minimum (P K J : ℕ) (z : ℝ) := sInf (scores P K J z)

theorem glb (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (hz : 0 ≤ z) :
    IsGLB (scores P K J z) (minimum P K J z) := by
  obtain ⟨_,_,hy,_⟩ := Uniform.search hp hk hj hz
  have hs : (scores P K J z).Nonempty := by
    obtain ⟨y,he,_⟩ := LongPattern.sharp hp hk hj hz (lt_add_one _)
    exact ⟨y,he⟩
  rwa [minimum,hy.csInf_eq hs]

theorem le_reference (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) (hz : 0 ≤ z) :
    minimum P K J z ≤ reference P K z := by
  by_contra! hh
  obtain ⟨y,he,hy⟩ := LongPattern.sharp hp hk hj hz hh
  exact hy.not_ge ((glb hp hk hj hz).1 he)

theorem Reduces.value (h : Reduces P K J z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hj : firstOddAtLeast K ≤ J) (hz : 0 ≤ z) :
    sInf (values P K z) = minimum P K J z :=
  (h.glb.mp (Cover.glb hp hk hj hz)).csInf_eq (values_nonempty hp hk hz)

theorem column (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) (ha : a < minimum P K J t) (hc : c.fits P K) (hi : c.k ≤ J) :
    ∀ᶠ z in 𝓝 t, ∀ n : ℕ, 1 ≤ n → 0 < counts c z n c.k → a < trial c z n := by
  have hh := ha.trans_le ((le_reference hp hk hj ht.le).trans (reference_le hp hk ht.le c hc))
  obtain ⟨N,hN⟩ := uniform_comparison c ht (f:=fun _ => a) continuousAt_const hh
  have hu : ∀ᶠ z in 𝓝 t, ∀ n ∈ Iio N, 1 ≤ n →
      0 < counts c z n c.k → a < trial c z n := by
    apply (eventually_all_finite (finite_Iio N)).mpr
    intro n _
    by_cases hn : 1 ≤ n
    · let d := resize c n hn
      by_cases hb : 0 < d.row t d.k
      · have hm : a < d.gap t := ha.trans_le ((glb hp hk hj ht.le).1 ⟨d,hc,hi,hb,rfl⟩)
        have hx := (d.gap_continuousAt hb).tendsto.eventually_const_lt hm
        exact hx.mono fun _ hz _ _ => hz
      filter_upwards [lt_mem_nhds ht] with z hz _ hs
      exact (hb ((d.row_transfer d.k (le_of_lt hz) ht).2 hs)).elim
    exact Eventually.of_forall fun _ he => (hn he).elim
  filter_upwards [hu,hN] with z he hl n hn hs
  rcases lt_or_ge n N with hw|hw
  · exact he n hw hn hs
  exact (hl n hw).2

end Patterns.Weighted.Cover
