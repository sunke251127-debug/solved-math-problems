import Patterns.ScoreThreeLengths
import Patterns.FiniteAxisFifteen

/-!
# A smaller interlacing test for the full two-interval problem

Only words of length at least 16 and score at least four can
witness an earlier failure followed by a later pass. All remaining
constraints need only be checked at the last activity. Up to score
three it suffices there to test the very last length.
-/

namespace Patterns.Weighted.ScoreThree
open Axis Joint FiniteAxis LocalAxis

variable {P K M N n : ℕ} {x y U : ℝ}

theorem length_tail (hp : 1 ≤ P) (hk : 1 ≤ K) (hx : 0 ≤ x)
    (hn : n ≤ N) (h : failureAt P K n x) : failureAt P K N x := by
  have he : (K = 2 ∨ K = 3) ∧ ∃ d : Track, d.base = true ∧ P = d.param := by
    obtain ⟨c,_,he,h⟩ := h
    obtain ⟨hl,d,u,hm,_⟩ := (possible hp hk he).mp ⟨x,hx,h⟩
    refine ⟨hl,?_⟩
    cases d with
    | asc => exact ⟨.desc,rfl,hm.cutoff⟩
    | desc => exact ⟨.desc,rfl,hm.cutoff⟩
    | longer => exact ⟨.longer,rfl,hm.cutoff⟩
  obtain ⟨ht,d,hd,rfl⟩ := he
  obtain ⟨i,rfl,hi⟩ := (length_iff hd ht hx).mp h
  apply (length_iff hd ht hx).mpr
  simp only [Track.word,Track.center] at hn
  refine ⟨N-(d.origin+d.offset),?_,Track.failure_tail hd ht hx hi (by omega)⟩
  simp only [Track.word,Track.center]
  omega

def barrier (P K N : ℕ) (x : ℝ) : Prop :=
  boundedFailure P K (min 15 N) x ∨ failureAt P K N x

def remaining (P K N : ℕ) (x : ℝ) : Prop :=
  ∃ c : Center, 16 ≤ c.n ∧ c.n ≤ N ∧ 4 ≤ c.k ∧ fails P K c x

theorem barrier_later (hp : 1 ≤ P) (hk : 1 ≤ K) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hl : M ≤ N) (h : barrier P K M x) : barrier P K N y := by
  rcases h with h|⟨c,rfl,he,h⟩
  · exact Or.inl (extend_failure (min_le_min_left _ hl)
      (permanent hp hk (min_le_left _ _) hx hxy h))
  exact Or.inr (length_tail hp hk (hx.trans hxy) hl ⟨c,rfl,he,irreversible hp hk he hx hxy h⟩)

theorem split_failure (hp : 1 ≤ P) (hk : 1 ≤ K) (hx : 0 ≤ x) :
    boundedFailure P K N x ↔ barrier P K N x ∨ remaining P K N x := by
  constructor
  · rintro ⟨c,hn,h⟩
    by_cases hs : c.n ≤ 15
    · exact Or.inl (Or.inl ⟨c,le_min hs hn,h⟩)
    by_cases ht : c.k ≤ 3
    · exact Or.inl (Or.inr (length_tail hp hk hx hn ⟨c,rfl,ht,h⟩))
    exact Or.inr ⟨c,by omega,hn,by omega,h⟩
  rintro ((h|⟨c,rfl,_,h⟩)|⟨c,_,hn,_,h⟩)
  · exact extend_failure (min_le_right _ _) h
  · exact ⟨_,le_rfl,h⟩
  exact ⟨_,hn,h⟩

def reduced (P K M N : ℕ) (U : ℝ) : Prop :=
  ∃ a b c d : ℝ, 0 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d ≤ U ∧
    remaining P K M a ∧ ¬remaining P K N b ∧
    remaining P K M c ∧ ¬remaining P K N d ∧ ¬barrier P K N d

theorem mixed_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : M ≤ N) :
    Mixed P K M N U ↔ reduced P K M N U := by
  unfold Mixed reduced
  refine exists_congr fun a => exists_congr fun b => exists_congr fun c => exists_congr fun d => ?_
  refine and_congr_right fun ha => and_congr_right fun hab => and_congr_right fun hbc =>
    and_congr_right fun hcd => and_congr_right fun _ => ?_
  have hb := ha.trans hab.le
  have hc := hb.trans hbc.le
  have hd := hc.trans hcd.le
  rw [split_failure hp hk ha,split_failure hp hk hb,split_failure hp hk hc,split_failure hp hk hd]
  have h₁ := barrier_later hp hk ha (hab.trans (hbc.trans hcd)).le hl
  have h₂ := barrier_later hp hk hb (hbc.trans hcd).le (le_refl N)
  have h₃ := barrier_later hp hk hc hcd.le hl
  tauto

theorem reduced_criterion (hp : 1 ≤ P) (hk : 1 ≤ K) :
    AtMostTwo (valid P K) ↔ ∀ M : ℕ, ∃ N ≥ M, ¬reduced P K M N M := by
  rw [criterion hp hk]
  exact forall_congr' fun _ => exists_congr fun _ => and_congr_right fun hl =>
    not_congr (mixed_iff hp hk hl)

theorem reduced_universal : Universal ↔
    ∀ M, ∃ N ≥ M, ∀ p ∈ parameters M, ¬reduced p.1 p.2 M N M := by
  rw [universal_iff]
  refine forall_congr' fun _ => exists_congr fun _ => and_congr_right fun hl => ?_
  exact forall_congr' fun _ => forall_congr' fun hp =>
    not_congr (mixed_iff hp.1.1 hp.2.1 hl)

end Patterns.Weighted.ScoreThree
