import Patterns.FiniteAxisOdd
import Patterns.FiniteAxisOrder

/-!
# Check every observation of a given word length

The first pass tests only the largest allowed lower bounds. If it
cannot discharge an observation, check each pair separately. An extra
predicate can record further information about the surviving cases.
-/

namespace Patterns.Weighted.FiniteAxis.IntPoly
open Axis Joint

def allPos (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f (i+1) && allPos f i

def both (f : Bool → Bool) := f false && f true

def safe (P K : ℕ) (q : Ratio) : Bool :=
  nonpos (flat K q) || nonpos (odd P (firstOddAtLeast K) q)

abbrev FilterTest := Bool → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def inspect (keep : FilterTest) (b u : Bool) (p n k : ℕ) : Bool :=
  let q := observation b u p n k
  safe p k q || allPos (fun P => allPos (fun K =>
    safe P K q || (keep b u p n k P K && single P K q)) k) p

def verify (keep : FilterTest) (n : ℕ) : Bool :=
  allPos (fun p => allPos (fun k => both (fun b => both (fun u =>
    inspect keep b u p n k))) (limit p n)) (n-2)

variable {n i P K : ℕ} {c : Center} {x : ℝ} {keep : FilterTest}

theorem allPos_sound {f : ℕ → Bool} (h : allPos f n) (hi : 1 ≤ i) (hl : i ≤ n) :
    f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allPos,Bool.and_eq_true] at h
    rcases hl.eq_or_lt with rfl|hl
    · exact h.1
    exact ih h.2 (by omega)

theorem both_sound {f : Bool → Bool} (h : both f) (b : Bool) : f b := by
  rw [both,Bool.and_eq_true] at h
  cases b
  · exact h.1
  exact h.2

theorem safe_sound (hp : 1 ≤ P) (hx : 0 ≤ x) (hi : 0 < c.row x c.k)
    (h : safe P K (encode c)) : reference P K x ≤ c.gap x := by
  by_contra! hl
  obtain ⟨ha,hb⟩ := (compare_iff hp hx hi K).mp hl
  rw [safe,Bool.or_eq_true] at h
  rcases h with h|h
  · exact ha.not_ge (value_nonpos h hx)
  exact hb.not_ge (value_nonpos h hx)

theorem inspect_sound (hp : 1 ≤ P) (hk : 1 ≤ K) (hx : 0 ≤ x) (hf : fails P K c x)
    (h : inspect keep c.base c.start c.p c.n c.k) :
    keep c.base c.start c.p c.n c.k P K ∧ single P K (encode c) := by
  simp only [inspect,Bool.or_eq_true] at h
  rcases h with h|h
  · exact False.elim (hf.2.2.not_ge ((monotone hp hk hx hf.1.1 hf.1.2).trans
      (safe_sound c.hp hx hf.2.1 h)))
  have he₀ := allPos_sound h hp hf.1.1
  have he := allPos_sound he₀ hk hf.1.2
  rw [Bool.or_eq_true,Bool.and_eq_true] at he
  exact he.resolve_left fun hh => hf.2.2.not_ge (safe_sound hp hx hf.2.1 hh)

theorem verify_sound (hp : 1 ≤ P) (hk : 1 ≤ K) (hx : 0 ≤ x) (hf : fails P K c x)
    (h : verify keep c.n) :
    keep c.base c.start c.p c.n c.k P K ∧ single P K (encode c) := by
  have ht := Joint.visible c hp hk hf.1 hf.2.1 hf.2.2.le
  have hi : c.k ≤ limit c.p c.n :=
    fit_limit c.hp c.hk hx (show c.fits c.p c.k from ⟨le_rfl,le_rfl⟩)
      hf.2.1 (hf.2.2.le.trans (monotone hp hk hx hf.1.1 hf.1.2)) le_rfl
  unfold verify at h
  have h₁ := allPos_sound h (show 1 ≤ c.p from c.hp) (by omega)
  have h₂ := allPos_sound h₁ c.hk hi
  have h₃ := both_sound h₂ c.base
  have h₄ := both_sound h₃ c.start
  exact inspect_sound hp hk hx hf h₄

end Patterns.Weighted.FiniteAxis.IntPoly
