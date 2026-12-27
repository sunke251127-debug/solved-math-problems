import Patterns.FixedRateEndpoint
import Patterns.FixedRateWide
import Patterns.FixedRateCandidate
import Patterns.FixedRateSix
import Patterns.FixedRateOrientation

/-!
# The switch between cutoffs eleven and twelve

At width six each center is below the supremum for
full-degree centers or below the best rational value,
unless it is itself a maximizing orientation III center.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Axis

variable {P K : ℕ} {c : Center}

theorem compare_orientations (hp : c.p=6) (hs : Space.Strip c 0 1) (hk : 4 ≤ c.k) :
    normalized c < eight c.k ∨
      (normalized c = eight c.k ∧ c.base=false ∧ c.start=false ∧ c.n=2*c.k+3) := by
  rw [of_limit (by omega : 2 ≤ c.p) hs.limit,Permanent.speed hs hk,hp,← eight_eq hk]
  by_cases h : c.base=false ∧ c.start=false
  · right
    refine ⟨by rw [h.1,h.2],h.1,h.2,?_⟩
    have he := hs.length
    simp [Joint.degreeShift,Joint.rowShift,h.1,h.2,hp] at he
    omega
  exact .inl (mul_lt_mul_of_pos_left (other_rate hk h) (by positivity))

theorem dichotomy (hp : 6 ≤ P) (hc : c.fits P K) :
    normalized c < cap P ∨
      (P=6 ∧ (normalized c < eight (max 6 K) ∨ At K c)) := by
  have hl : 2 ≤ P := by omega
  have h := hc.1
  rcases lt_or_ge c.n (Ratio.needed c) with hn|hn
  · rcases wide (hp.trans h) hn with he|⟨hw,hs,hk⟩
    · exact .inl (short_lt hl h he)
    right
    refine ⟨by omega,?_⟩
    have hd := compare_orientations hw hs hk
    by_cases he : c.k=max 6 K
    · rcases hd with ht|⟨_,hb,hu,hn'⟩
      · exact .inl (by rw [← he]; exact ht)
      exact .inr ⟨hw,hb,hu,he,hn'⟩
    have hm := eight_best (by omega : 3 ≤ c.k) hc.2 he
    rcases hd with ht|⟨ht,_⟩
    · exact .inl (ht.trans hm)
    exact .inl (by rw [ht]; exact hm)
  exact .inl (full_lt hl h hn)

theorem six_upper (hK : K ≤ 11) : cap 6 < eight (max 6 K) := by
  have h : cap 6 ≤ 1/8 := by
    apply (cap_lub (by decide : 2 ≤ 6)).2
    rintro _ ⟨r,hr,rfl⟩
    exact (eighth hr).le
  exact h.trans_lt (eleven hK)

theorem six_lower (hK : 12 ≤ K) : eight (max 6 K) < cap 6 := by
  rw [max_eq_right (by omega : 6 ≤ K)]
  exact (beaten hK).trans_le (shape_le (by decide) (by norm_num))

theorem before_switch (hK : K ≤ 11) (hc : c.fits 6 K) :
    normalized c < eight (max 6 K) ∨ At K c := by
  rcases dichotomy le_rfl hc with h|⟨_,h⟩
  · exact .inl (h.trans (six_upper hK))
  exact h

theorem after_switch (hp : 6 ≤ P) (hK : P=6 → 12 ≤ K) (hc : c.fits P K) :
    normalized c < cap P := by
  rcases dichotomy hp hc with h|⟨rfl,h|h⟩
  · exact h
  · exact h.trans (six_lower (hK rfl))
  rw [h.value.2.2]
  exact six_lower (hK rfl)

end Patterns.Weighted.FixedRate
