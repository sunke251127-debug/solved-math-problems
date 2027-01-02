import Patterns.AxisClosed
import Mathlib.Data.Finite.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# Finite tests at bounded word lengths

A word cannot contain an extra longer than itself. In that case
its whole row is independent of the activity and the unit-interval
theorem gives a strict comparison at every activity. The remaining
centers at bounded lengths lie in an explicit finite box.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Set Low Switch
open TwoRun (occurrences)

theorem occurrences_le (v w : List Bool) : occurrences v w ≤ w.length := by
  induction w with
  | nil => simp [occurrences]
  | cons a w ih =>
    rw [occurrences, List.length_cons]
    split <;> omega

theorem absent (v w : List Bool) (h : w.length < v.length) : occurrences v w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have he : ¬ (v.isPrefixOf (a::w) = true) :=
      fun ht => h.not_ge (List.isPrefixOf_iff_prefix.mp ht).length_le
    rw [occurrences, if_neg he, zero_add, ih (by simp at h; omega)]

private theorem same_sum (n : ℕ) (f g : List Bool → ℝ)
    (h : ∀ w, w.length = n → f w = g w) : sumWords n f = sumWords n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [sumWords,sumWords]
    apply ih
    intro w hw
    rw [h (false::w) (by simp [hw]), h (true::w) (by simp [hw])]

variable (c : Center) {P K N : ℕ} {z : ℝ}

theorem score_le (h : 0 < c.row z c.k) : c.k ≤ 2*c.n := by
  by_contra! ht
  have he : c.row z c.k = 0 := by
    unfold Center.row
    cases hn : c.n with
    | zero => rfl
    | succ n =>
      rw [count,← sw_zero n]
      apply same_sum
      intro w hw
      have ha := occurrences_le [c.base,!c.base] (w++[true])
      have hb := occurrences_le (block c.start (c.a+1) (c.b+1)) (w++[true])
      simp only [List.length_append, List.length_cons, List.length_nil, hw] at ha hb
      rw [mark, if_neg (by omega)]
  exact h.ne' he

theorem inactive (hl : c.n < c.p+2) (t : ℝ) (k : ℕ) :
    c.row t k = c.row 0 k := by
  unfold Center.row
  cases hn : c.n with
  | zero => rfl
  | succ n =>
    rw [count, count]
    apply same_sum
    intro w hw
    have he := absent (block c.start (c.a+1) (c.b+1)) (w++[true]) (by
      simp [block,hw]
      unfold Center.p at hl
      omega)
    simp only [he,mark,pow_zero]

theorem reference_zero (P : ℕ) (hk : 1 ≤ K) : reference P K 0 = scale 1 K := by
  have hj := (firstOddAtLeast_pos K hk)
  have hh : (K:ℝ) ≤ firstOddAtLeast K := by exact_mod_cast le_firstOddAtLeast K
  simp only [reference,oddGap,loss,zero_div,zero_pow (show firstOddAtLeast K ≠ 0 by omega),
    mul_zero, sub_zero,mul_one]
  apply min_eq_left
  unfold scale
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

theorem visible (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K) (hi : 0 < c.row z c.k)
    (h : c.gap z ≤ reference P K z) : c.p+2 ≤ c.n := by
  by_contra! hl
  have he : c.gap z = c.gap 0 := by simp only [Center.gap,inactive c hl z]
  have ht := unit_strict hp hk (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    c hc (by rwa [← inactive c hl z])
  rw [reference_zero P hk,← he] at ht
  exact ht.not_ge (h.trans (min_le_left _ _))

def box (P K N : ℕ) : Set Center :=
  {c | c.fits P K ∧ c.n ≤ N ∧ c.p+2 ≤ c.n ∧ c.k ≤ 2*c.n}

theorem box_finite (P K N : ℕ) : (box P K N).Finite := by
  let code (d : Center) := (d.base,d.start,d.a,d.b,d.n,d.k)
  have hf := (finite_univ (α:=Bool)).prod ((finite_univ (α:=Bool)).prod
    ((finite_Iic N).prod ((finite_Iic N).prod ((finite_Iic N).prod (finite_Iic (2*N))))))
  apply Set.Finite.of_injOn (f:=code) _ _ hf
  · rintro d ⟨_,hn,hp,hk⟩
    unfold Center.p at hp
    exact ⟨mem_univ _,mem_univ _,by change d.a ≤ N; omega,by change d.b ≤ N; omega,
      hn,by change d.k ≤ 2*N; omega⟩
  · intro d _ e _ he
    cases d
    cases e
    simp only [code, Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := he
    rfl

theorem bounded_test (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K) (hn : c.n ≤ N)
    (hi : 0 < c.row z c.k) (h : c.gap z ≤ reference P K z) :
    c ∈ box P K N :=
  ⟨hc,hn,visible c hp hk hc hi h,score_le c hi⟩

end Patterns.Weighted.Joint
