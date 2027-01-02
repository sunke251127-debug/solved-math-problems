import Patterns.LocalScore
import Patterns.TurningColumns

/-!
# A finite rectangle controls the infimum and all ties

The score and pattern estimates are separate. The latter is
needed only at finitely many scores and for words long enough
to contain the extra pattern. The reference can be negative.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

/-- The fixed-score tail. Compare only words of length at least p+2. -/
def PatternTail (P K : ℕ) (U : ℝ) :=
  ∀ J : ℕ, ∃ R : ℕ, ∀ z ∈ Icc 1 U, ∀ c : Center, c.fits P K →
    c.k ≤ J → R < c.p → c.p+2 ≤ c.n → 0 < c.row z c.k → reference P K z < c.gap z

/-- Every supported observation at or below D is either inside the
rectangle or strictly beaten by a bounded observation inside it. -/
def Rectangle (P K B : ℕ) (z : ℝ) :=
  ∀ c : Center, c.fits P K → 0 < c.row z c.k → c.gap z ≤ reference P K z →
    (c.p ≤ B ∧ c.k ≤ B) ∨
    ∃ d : Center, d.fits P K ∧ d.p ≤ B ∧ d.k ≤ B ∧ d.n ≤ B ∧
      0 < d.row z d.k ∧ d.gap z < c.gap z

def Rectangles (P K : ℕ) :=
  ∀ U : ℝ, 1 ≤ U → ∃ B, ∀ z ∈ Icc 1 U, Rectangle P K B z

variable {P K B : ℕ} {U z t : ℝ} {c : Center}

theorem rectangle (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : ∃ J, ∀ z ∈ Icc 1 U, ScoreCut P K J z)
    (hl : PatternTail P K U) : ∃ B, ∀ z ∈ Icc 1 U, Rectangle P K B z := by
  obtain ⟨J,hJ⟩ := hs
  obtain ⟨R,hR⟩ := hl J
  refine ⟨max J R,?_⟩
  intro z hz c hc hi he
  rcases le_or_gt c.k J with h|h
  · have h' : c.p ≤ R := le_of_not_gt fun hu =>
      he.not_gt (hR z hz c hc h hu (visible c hp hk hc hi he) hi)
    exact .inl ⟨h'.trans (le_max_right _ _),h.trans (le_max_left _ _)⟩
  obtain ⟨d,hd,hp',hk',hn',hi',hg⟩ := hJ z hz c hc h hi
  exact .inr ⟨d,hd,hp'.trans (le_max_left _ _),hk'.trans (le_max_left _ _),
    hn'.trans (le_max_left _ _),hi',hg⟩

theorem rectangles_of_estimates (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hi : ∀ z, 1 ≤ z → Improvement P K z)
    (hs : ∀ U, 1 ≤ U → ScoreTail P K U)
    (hl : ∀ U, 1 ≤ U → PatternTail P K U) : Rectangles P K := by
  intro U hu
  apply rectangle hp hk _ (hl U hu)
  exact (hs U hu).cut hp hk fun z hz =>
    (separated_iff hp (zero_lt_one.trans_le hz.1)).mpr (hi z hz.1)

theorem Rectangle.cover (h : Rectangle P K B z) : covers P K (box P K (B+2)) z := by
  intro c hc
  rcases h c hc.1 hc.2.1 hc.2.2.le with ⟨hp,hk⟩|⟨d,hd,hp,hk,_,hi,hg⟩
  · exact ⟨_,Turning.in_box hc.1 hp hk,c.n,c.hn,hc.2.1,le_rfl⟩
  exact ⟨_,Turning.in_box hd hp hk,d.n,d.hn,hi,hg.le⟩

theorem Rectangle.detect (h : Rectangle P K B z) (hf : fails P K c z) :
    ∃ d : Center, d.p ≤ B ∧ d.k ≤ B ∧ fails P K d z := by
  rcases h c hf.1 hf.2.1 hf.2.2.le with ⟨hp,hk⟩|⟨d,hd,hp,hk,_,hi,hg⟩
  · exact ⟨c,hp,hk,hf⟩
  exact ⟨d,hp,hk,hd,hi,hg.trans hf.2.2⟩

theorem optimizer_le (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) (ho : optimizer P K c z) :
    c.gap z ≤ reference P K z := by
  by_contra! hh
  obtain ⟨y,hy,hl⟩ := value_lt hp hk hz hh
  exact hl.not_ge (ho.2.2.2 hy)

theorem Rectangle.winner (h : Rectangle P K B z) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hz : 0 ≤ z) (ho : optimizer P K c z) : c.p ≤ B ∧ c.k ≤ B := by
  rcases h c ho.1 ho.2.1 (optimizer_le hp hk hz ho) with hb|⟨d,hd,_,_,_,hi,hg⟩
  · exact hb
  exact (hg.not_ge (ho.2.2.2 ⟨d,hd,hi,rfl⟩)).elim

end Patterns.Weighted.LocalAxis
