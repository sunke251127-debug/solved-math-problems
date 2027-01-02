import Patterns.FiniteAxisCriterion

/-!
# Counting the returns still separated by the shorter failures

Mark a return of the N-word test if the open gap immediately before
it contains an M-word failure. Equality of two interval endpoints
does not join their interiors. A passing singleton remains a return.
-/

noncomputable section
namespace Patterns.Weighted.FiniteAxis
open Axis Joint LocalAxis Set Filter

def marks (P K M N : ℕ) (U : ℝ) :=
  {t | t ≤ U ∧ ¬boundedFailure P K N t ∧
    ∃ x : ℝ, 0 ≤ x ∧ x < t ∧ boundedFailure P K M x ∧
      ∀ y ∈ Ioo x t, boundedFailure P K N y}

variable {P K M N L : ℕ} {U t u x y : ℝ}

theorem marks_subset (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : M ≤ N) :
    marks P K M N U ⊆ positive P K N U := by
  rintro t ⟨ht,he,x,hx,hxt,hf,hh⟩
  obtain ⟨s,hs,hxs,hst,hse⟩ := last_success hp hk hx hxt (extend_failure hl hf) he
  have h : s = t := hst.eq_of_not_lt fun h' => hse (hh s ⟨hxs,h'⟩)
  exact ⟨h ▸ hs,ht,he⟩

theorem marks_finite (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : M ≤ N) (U : ℝ) :
    (marks P K M N U).Finite :=
  (positive_finite hp hk N U).subset (marks_subset hp hk hl)

theorem next_mark (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : M ≤ N) (hx : 0 ≤ x)
    (hxy : x < y) (hy : y ≤ U) (hf : boundedFailure P K M x)
    (he : ¬boundedFailure P K N y) :
    ∃ t ∈ marks P K M N U, x < t ∧ t ≤ y ∧ ∀ z ∈ Ioo x t, boundedFailure P K N z := by
  have hx' := extend_failure hl hf
  obtain ⟨w,hw,hxw,hwy,hwe⟩ := last_success hp hk hx hxy hx' he
  let S := positive P K N y ∩ Ioi x
  have hs : S.Finite := (positive_finite hp hk N y).inter_of_left _
  obtain ⟨t,⟨⟨_,hty,ht⟩,hxt⟩,hm⟩ :=
    Set.exists_min_image S id hs ⟨w,⟨hw,hwy,hwe⟩,hxw⟩
  have hh : ∀ z ∈ Ioo x t, boundedFailure P K N z := by
    intro z hz
    by_contra hn
    obtain ⟨v,hv,hxv,hvz,hve⟩ := last_success hp hk hx hz.1 hx' hn
    have hvt := hvz.trans_lt hz.2
    exact hvt.not_ge (hm v ⟨⟨hv,hvt.le.trans hty,hve⟩,hxv⟩)
  exact ⟨t,⟨hty.trans hy,ht,x,hx,hxt,hf,hh⟩,hxt,hty,hh⟩

theorem two_marks (hl : M ≤ N) (ht : t ∈ marks P K M N U)
    (hu : u ∈ marks P K M N U) (h : t < u) : Mixed P K M N U := by
  obtain ⟨_,ht,x,hx,hxt,hfx,_⟩ := ht
  obtain ⟨hu,hue,y,_,hyu,hfy,hy⟩ := hu
  have hty : t < y := lt_of_not_ge fun hyt => ht (by
    rcases hyt.eq_or_lt with he|he
    · exact he ▸ extend_failure hl hfy
    exact hy t ⟨he,h⟩)
  exact ⟨x,t,y,u,hx,hxt,hty,hyu,hu,hfx,ht,hfy,hue⟩

theorem marks_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : M ≤ N) :
    (marks P K M N U).ncard ≤ 1 ↔ ¬Mixed P K M N U := by
  haveI : Finite ↥(marks P K M N U) := (marks_finite hp hk hl U).to_subtype
  rw [ncard_le_one_iff_subsingleton]
  constructor
  · rintro hs ⟨a,b,c,d,ha,hab,hbc,hcd,hu,fa,hb,fc,hd⟩
    obtain ⟨s,hs',_,hsb,_⟩ :=
      next_mark hp hk hl ha hab ((hbc.trans hcd).le.trans hu) fa hb
    obtain ⟨t,ht,hct,_,_⟩ := next_mark hp hk hl (ha.trans (hab.trans hbc).le) hcd hu fc hd
    exact (hsb.trans_lt (hbc.trans hct)).ne (hs hs' ht)
  intro he t ht u hu
  exact le_antisymm (le_of_not_gt fun h => he (two_marks hl hu ht h))
    (le_of_not_gt fun h => he (two_marks hl ht hu h))

theorem count_criterion (hp : 1 ≤ P) (hk : 1 ≤ K) :
    AtMostTwo (valid P K) ↔ ∀ M : ℕ, ∃ N ≥ M, (marks P K M N M).ncard ≤ 1 := by
  rw [criterion hp hk]
  exact forall_congr' fun _ => exists_congr fun _ => and_congr_right fun hl =>
    (marks_iff hp hk hl).symm

end Patterns.Weighted.FiniteAxis
