import Patterns.EnvelopeUnit
import Patterns.LowColumn
import Patterns.Cutoff

/-!
# The validity set for literal weighted words

The pattern exponents are a+1 and b+1. A center fixes two orientations,
the split, the word length and the score, leaving only the activity free.
Using IsGLB keeps the assertion meaningful even before any global lower
bound has been established. Arbitrary weights and arbitrarily large
lengths are allowed in the sharpness theorem.
-/

noncomputable section
namespace Patterns.Weighted.Axis
open Set Filter Family Low

structure Center where
  base : Bool
  start : Bool
  a : ℕ
  b : ℕ
  n : ℕ
  k : ℕ
  hp : 1 ≤ a+b
  hn : 1 ≤ n
  hk : 1 ≤ k

namespace Center

def p (c : Center) := c.a + c.b

def fits (c : Center) (P K : ℕ) : Prop := P ≤ c.p ∧ K ≤ c.k

/-- The score restriction is on the center. The neighbors use the
original row, including at the first retained score. -/
def row (c : Center) (z : ℝ) (i : ℕ) : ℝ :=
  count c.base c.start (c.a+1) (c.b+1) z c.n i

def gap (c : Center) (z : ℝ) : ℝ :=
  ((c.k:ℝ)+1) * (1 - c.row z (c.k-1) * c.row z (c.k+1) / c.row z c.k ^ 2)

def atWeight (c : Center) (z : ℝ) (hz : 0 ≤ z) : Family z :=
  ⟨c.base,c.start,c.a,c.b,c.hp,z,hz,le_rfl⟩

def ofFamily {Z : ℝ} (w : Family Z) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : Center :=
  ⟨w.base,w.start,w.a,w.b,n,k,w.hp,hn,hk⟩

theorem gap_eq {Z : ℝ} (w : Family Z) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (ofFamily w n k hn hk).gap w.z = w.gap false n k := rfl

end Center

/-- The smaller of the scale term and the first retained odd term. -/
def reference (P K : ℕ) (z : ℝ) : ℝ :=
  min (scale 1 K) (oddGap (firstOddAtLeast K) (z/(P:ℝ)^2))

/-- All finite positive-center values at this *fixed* activity. -/
def values (P K : ℕ) (z : ℝ) : Set ℝ :=
  {x | ∃ c : Center, c.fits P K ∧ 0 < c.row z c.k ∧ x = c.gap z}

/-- Equality of the global infimum with the reference. -/
def valid (P K : ℕ) : Set ℝ :=
  {z | 0 ≤ z ∧ IsGLB (values P K z) (reference P K z)}

variable {P K : ℕ} {z η : ℝ}

theorem odd_le_succ (K : ℕ) : firstOddAtLeast K ≤ K+1 := by
  unfold firstOddAtLeast
  split <;> omega

theorem reference_eq (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    reference P K z = envelope P hp z hz K :=
  (envelope_normalized P hp z hz K _ hk (le_firstOddAtLeast K)
    (odd_le_succ K) (firstOddAtLeast_odd K)).symm

/-- No larger target can hold, even on an arbitrary tail of word lengths.
One descending family suffices at every sufficiently large length. -/
theorem sharp_tail (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (hη : reference P K z < η) :
    ∃ (w : Family z) (k : ℕ), w.base = true ∧ w.start = true ∧
      P ≤ w.a+w.b ∧ w.z = z ∧ (k=K ∨ k=K+1) ∧
      ∀ᶠ n in atTop, 0 < w.words n k ∧ w.gap false n k < η := by
  rw [reference_eq hp hk hz] at hη
  obtain ⟨w,k,hb,hs,hl,hw,hi,h⟩ := envelope_witness P hp z hz K hk hη
  exact ⟨w,k,hb,hs,hl,hw,hi,(w.supported_eventually k).and
    ((w.gap_tendsto false k (by omega)).eventually_lt_const h)⟩

theorem value_lt (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z)
    (hη : reference P K z < η) : ∃ x ∈ values P K z, x < η := by
  obtain ⟨w,k,_,_,hl,hw,hi,h⟩ := sharp_tail hp hk hz hη
  obtain ⟨n,hn,hb,hg⟩ := ((eventually_ge_atTop 1).and h).exists
  let c := Center.ofFamily w n k hn (by omega)
  refine ⟨_,⟨c,⟨hl,show K ≤ k by omega⟩,?_,rfl⟩,?_⟩
  · rw [← hw]
    exact hb
  · rw [← hw]
    exact hg

theorem values_nonempty (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    (values P K z).Nonempty := by
  obtain ⟨x,hx,_⟩ := value_lt hp hk hz (lt_add_one (reference P K z))
  exact ⟨x,hx⟩

/-- All infinite quantifiers in the comparison concern individual finite
words. No minimizer, compactness, or bound on the activity is assumed. -/
theorem valid_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    z ∈ valid P K ↔ ∀ c : Center, c.fits P K → 0 < c.row z c.k →
      reference P K z ≤ c.gap z := by
  constructor
  · exact fun h c hc hi => h.2.1 ⟨c,hc,hi,rfl⟩
  intro h
  refine ⟨hz, ?_, ?_⟩
  · rintro x ⟨c,hc,hi,rfl⟩
    exact h c hc hi
  · intro b hb
    by_contra! hlt
    obtain ⟨x,hx,he⟩ := value_lt hp hk hz hlt
    exact he.not_ge (hb hx)

theorem failure_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    z ∉ valid P K ↔ ∃ c : Center, c.fits P K ∧ 0 < c.row z c.k ∧
      c.gap z < reference P K z := by
  rw [valid_iff hp hk hz]
  push Not
  rfl

/-- The boundedness conjunct prevents Lean's default real infimum of an
unbounded set from giving a spurious equality at a zero reference. -/
theorem valid_sInf_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    z ∈ valid P K ↔ BddBelow (values P K z) ∧ sInf (values P K z) = reference P K z := by
  have ne := values_nonempty hp hk hz
  refine ⟨fun h => ⟨⟨_,h.2.1⟩,h.2.csInf_eq ne⟩, ?_⟩
  rintro ⟨hb,he⟩
  exact ⟨hz,he ▸ isGLB_csInf ne hb⟩

theorem unit_strict (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : z ∈ Icc (0:ℝ) 1)
    (c : Center) (hc : c.fits P K) (hi : 0 < c.row z c.k) :
    reference P K z < c.gap z := by
  let w : Family := ⟨c.base,c.start,c.a,c.b,c.hp,z,hz.1,hz.2⟩
  rw [reference_eq hp hk hz.1]
  exact envelope_strict P hp z hz.1 w hc.1 le_rfl K c.n c.k hk c.hn hc.2 hi

theorem unit_valid (hp : 1 ≤ P) (hk : 1 ≤ K) : Icc (0:ℝ) 1 ⊆ valid P K := by
  intro z hz
  exact (valid_iff hp hk hz.1).mpr fun c hc hi => (unit_strict hp hk hz c hc hi).le

end Patterns.Weighted.Axis
