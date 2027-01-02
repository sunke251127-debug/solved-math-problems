import Patterns.FiniteAxisTriangle

/-!
# One finite test for all parameters at any fixed horizon

The two strict failures have length at most M. They force both
parameters into a finite set independently of N. This lets
us choose a common comparison length, even though the underlying
conjecture quantifies over every pair of positive integers.
-/

noncomputable section
namespace Patterns.Weighted.FiniteAxis
open Axis Joint LocalAxis Set Filter

def limit (P M : ℕ) :=
  if P = 1 then 2*M/3-1 else min (M/2-1) ((M+4-P)/2)

def parameters (M : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 ∈ Icc 1 (M-2) ∧ p.2 ∈ Icc 1 (limit p.1 M)}

def Universal : Prop :=
  ∀ P K : ℕ, 1 ≤ P → 1 ≤ K → AtMostTwo (valid P K)

def Cleared (M N : ℕ) : Prop :=
  ∀ p ∈ parameters M, ¬Mixed p.1 p.2 M N M

variable {P K M N L H : ℕ} {U : ℝ}

theorem fit_limit {c : Center} {z : ℝ} (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hz : 0 ≤ z) (hc : c.fits P K) (hi : 0 < c.row z c.k)
    (h : c.gap z ≤ reference P K z) (hn : c.n ≤ M) : K ≤ limit P M := by
  have h₁ := fit_bound hp hz hc h
  unfold limit
  by_cases hp' : P = 1
  · rw [if_pos hp'] at h₁ ⊢
    omega
  have hl : 2 ≤ c.p := le_trans (show 2 ≤ P by omega) hc.1
  have h₂ := triangle hp hk hz hc hi h hl
  obtain ⟨hp₀,hk₀⟩ := hc
  rw [if_neg hp'] at h₁ ⊢
  omega

theorem parameters_finite (M : ℕ) : (parameters M).Finite :=
  ((finite_Icc 1 (M-2)).prod (finite_Icc 1 M)).subset (by
    rintro ⟨p,k⟩ ⟨hp,hk,h⟩
    change k ≤ limit p M at h
    unfold limit at h
    exact ⟨hp,hk,show k ≤ M by split at h <;> omega⟩)

theorem Mixed.small (h : Mixed P K M N U) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    (P,K) ∈ parameters M := by
  obtain ⟨_,_,_,_,ha,_,_,_,_,⟨i,hn,hf,hi,hs⟩,_⟩ := h
  have h₁ := Joint.visible i hp hk hf hi hs.le
  have h₂ := fit_limit hp hk ha hf hi hs.le hn
  have hp' := hf.1
  exact ⟨⟨hp,show P ≤ M-2 by omega⟩,hk,h₂⟩

theorem cleared_iff :
    Cleared M N ↔ ∀ P K : ℕ, 1 ≤ P → 1 ≤ K → ¬Mixed P K M N M := by
  constructor
  · exact fun h P K hp hk hx => h (P,K) (hx.small hp hk) hx
  exact fun h p hp => h p.1 p.2 hp.1.1 hp.2.1

theorem Cleared.mono (h : Cleared M N) (hl : L ≤ M) (hh : N ≤ H) :
    Cleared L H :=
  cleared_iff.mpr fun P K hp hk hx => cleared_iff.mp h P K hp hk
    ((hx.grow hl (Nat.cast_le.mpr hl)).weaken hh)

theorem certificate (hl : M ≤ N) :
    Cleared M N ↔ ∀ p ∈ parameters M, (marks p.1 p.2 M N M).ncard ≤ 1 :=
  ⟨fun h p hp => (marks_iff hp.1.1 hp.2.1 hl).mpr (h p hp),
   fun h p hp => (marks_iff hp.1.1 hp.2.1 hl).mp (h p hp)⟩

theorem Universal.eventually_cleared (h : Universal) (M : ℕ) :
    ∀ᶠ N in atTop, Cleared M N :=
  (eventually_all_finite (parameters_finite M)).mpr fun p hp =>
    clears hp.1.1 hp.2.1 (h p.1 p.2 hp.1.1 hp.2.1) M M

theorem universal_iff : Universal ↔ ∀ M, ∃ N ≥ M, Cleared M N := by
  constructor
  · exact fun h M => ((eventually_ge_atTop M).and (h.eventually_cleared M)).exists
  intro h P K hp hk
  refine (criterion hp hk).mpr fun M => ?_
  obtain ⟨N,hl,hn⟩ := h M
  exact ⟨N,hl,cleared_iff.mp hn P K hp hk⟩

theorem universal_counts : Universal ↔
    ∀ M, ∃ N ≥ M, ∀ p ∈ parameters M, (marks p.1 p.2 M N M).ncard ≤ 1 := by
  rw [universal_iff]
  exact forall_congr' fun _ => exists_congr fun _ => and_congr_right fun hl => certificate hl

theorem cofinal : Universal ↔ ∀ L, ∃ M ≥ L, ∃ N, Cleared M N := by
  rw [universal_iff]
  constructor
  · intro h L
    obtain ⟨N,_,hn⟩ := h L
    exact ⟨L,le_rfl,N,hn⟩
  intro h L
  obtain ⟨M,hl,N,hn⟩ := h L
  exact ⟨max L N,le_max_left _ _,hn.mono hl (le_max_right _ _)⟩

end Patterns.Weighted.FiniteAxis
