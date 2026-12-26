import Patterns.FiniteAxisCuts

/-!
# Two finite lists detect a mixed alternation

The failures are witnessed by words of length at most M. The two
successes must pass every word through length N, with M ≤ N. Sample
the failures on the left of M-contacts and the successes exactly
at N-contacts. No actual validity assumption is made on a sample.
-/

noncomputable section
namespace Patterns.Weighted.FiniteAxis
open Axis Joint LocalAxis Set

def Mixed (P K M N : ℕ) (U : ℝ) :=
  ∃ a b c d : ℝ, 0 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d ≤ U ∧
    boundedFailure P K M a ∧ ¬boundedFailure P K N b ∧
    boundedFailure P K M c ∧ ¬boundedFailure P K N d

def negative (P K M : ℕ) (f : ℝ → ℚ) :=
  (fun t => (f t:ℝ)) '' {t ∈ cuts P K M | boundedFailure P K M (f t)}

def positive (P K N : ℕ) (U : ℝ) :=
  {t ∈ cuts P K N | t ≤ U ∧ ¬boundedFailure P K N t}

def interlaces (A B : Set ℝ) :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ A, ∃ d ∈ B, a < b ∧ b < c ∧ c < d

variable {P K M N L : ℕ} {U V : ℝ} {f : ℝ → ℚ}

theorem Mixed.weaken (h : Mixed P K M N U) (hl : L ≤ N) :
    Mixed P K M L U := by
  obtain ⟨a,b,c,d,ha,hab,hbc,hcd,hu,fa,hb,fc,hd⟩ := h
  exact ⟨a,b,c,d,ha,hab,hbc,hcd,hu,fa,mt (extend_failure hl) hb,fc,mt (extend_failure hl) hd⟩

theorem Mixed.grow (h : Mixed P K M N U) (hl : M ≤ L) (hu : U ≤ V) :
    Mixed P K L N V := by
  obtain ⟨a,b,c,d,ha,hab,hbc,hcd,hd,fa,hb,fc,he⟩ := h
  exact ⟨a,b,c,d,ha,hab,hbc,hcd,hd.trans hu,extend_failure hl fa,hb,extend_failure hl fc,he⟩

theorem sample_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : M ≤ N)
    (hf : ∀ t ∈ cuts P K M, Probe P K M t (f t)) :
    Mixed P K M N U ↔ interlaces (negative P K M f) (positive P K N U) := by
  constructor
  · rintro ⟨a,b,c,d,ha,hab,hbc,hcd,hd,fa,hb,fc,he⟩
    have hb' := mt (extend_failure (P:=P) (K:=K) (x:=b) hl) hb
    have he' := mt (extend_failure (P:=P) (K:=K) (x:=d) hl) he
    obtain ⟨t,ht,htb,hft,_⟩ := first_failure hp hk hf ha hab fa hb'
    obtain ⟨u,hu,hud,hfu,hbu⟩ :=
      first_failure hp hk hf (ha.trans (hab.trans hbc).le) hcd fc he'
    obtain ⟨r,hr,htr,hrb,hfr⟩ := last_success hp hk (hf t ht).1.le htb
      (extend_failure hl hft) hb
    obtain ⟨s,hs,hus,hsd,hfs⟩ := last_success hp hk (hf u hu).1.le hud
      (extend_failure hl hfu) he
    exact ⟨_,⟨t,⟨ht,hft⟩,rfl⟩,r,⟨hr,hrb.trans ((hbc.trans hcd).le.trans hd),hfr⟩,
      _,⟨u,⟨hu,hfu⟩,rfl⟩,s,⟨hs,hsd.trans hd,hfs⟩,htr,hrb.trans_lt (hbu b hbc.le hb'),hus⟩
  rintro ⟨_,⟨t,⟨ht,hft⟩,rfl⟩,b,⟨_,_,hb⟩,_,⟨u,⟨_,hfu⟩,rfl⟩,d,⟨_,hd,he⟩,hab,hbc,hcd⟩
  exact ⟨f t,b,f u,d,(hf t ht).1.le,hab,hbc,hcd,hd,hft,hb,hfu,he⟩

end Patterns.Weighted.FiniteAxis
