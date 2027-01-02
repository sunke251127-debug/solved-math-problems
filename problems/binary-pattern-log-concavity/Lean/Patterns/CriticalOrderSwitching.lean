import Patterns.CriticalOrderTransfer

/-!
# A contact-by-contact test for the full infimum

This test allows contacts with zero derivative. The weights beating
different contacts may be chosen separately. A finite cover of strict
failures is the only local reduction hypothesis on the right.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern Filter Topology Set

variable {P K J : ℕ} {c d : Center} {t : ℝ}

namespace Switches

variable (h : Switches P K c t)

/-- A fixed supported center is sometimes strictly beaten arbitrarily
close on the right. The neighborhood may depend on the center. -/
def Overtakes (d : Center) := ∃ᶠ z in 𝓝[>] t, h.winningValue z < d.gap z

theorem overtakes (hk : 1 ≤ K) (hv : t ∈ valid P K)
    (hr : RightCover P K t) (hi : ¬FiniteFormulas P K t)
    (hd : contact P K d t) : h.Overtakes d := by
  obtain ⟨J,hj,he⟩ := (cover_iff_band h.hp hk h.root_pos h.root).mp hr
  let B := max J d.k
  have hj' : firstOddAtLeast K ≤ B := hj.trans (le_max_left _ _)
  have hh : ∀ᶠ z in 𝓝[>] t, Matches P K B z :=
    he.mono fun _ hm => hm.larger (le_max_left _ _)
  have hw := LongPattern.valid_subset h.hp hk hj' hv
  have hf : ¬Formulas (scores P K B) t := fun hx => hi ((same_formulas hh).mpr hx)
  intro hn
  have hm : d ∈ early P K B t := by
    refine ⟨le_max_right _ _,?_⟩
    filter_upwards [hn,h.right] with z hz hne
    have hs := (d.row_transfer _ h.root_pos.le (h.root_pos.trans hne.2)).2 hd.2.1
    exact ⟨hd.1,hs,(le_of_not_gt hz).trans_lt (h.improvement hne)⟩
  exact ((h.infinite_iff hk hj' hw).mp hf) (hn.mono fun _ hz h' => hz (h' d hm))

theorem must_switch (hk : 1 ≤ K) (hv : t ∈ valid P K) (hr : RightCover P K t)
    (ho : ∀ d, contact P K d t → h.Overtakes d) : ¬FiniteFormulas P K t := by
  intro hf
  obtain ⟨d,hd⟩ := (covered_formulas h.hp hk h.root_pos h.root hr).mp hf
  have ha : ∀ᶠ z in 𝓝[>] t, d.gap z ≤ h.winningValue z := by
    filter_upwards [hd,h.right] with z hz hn
    exact hz.2.2.2 (h.global_member hn)
  have he : ∀ᶠ z in 𝓝[>] t, fails P K d z := by
    filter_upwards [hd,ha,h.right] with z hz hl hn
    exact ⟨hz.1,hz.2.1,hl.trans_lt (h.improvement hn)⟩
  have hc := contact_of_frequent h.hp hk h.root_pos hv he.frequently
  exact ho d hc (ha.mono fun _ hl => hl.not_gt)

theorem contact_criterion (hk : 1 ≤ K) (hv : t ∈ valid P K) (hr : RightCover P K t) :
    ¬FiniteFormulas P K t ↔ ∀ d, contact P K d t → h.Overtakes d :=
  ⟨fun hi _ => h.overtakes hk hv hr hi,h.must_switch hk hv hr⟩

theorem fixed_contact_iff (hk : 1 ≤ K) (hv : t ∈ valid P K) (hr : RightCover P K t) :
    fixedMinimum P K t ↔ ∃ d, contact P K d t ∧
      ∀ᶠ z in 𝓝[>] t, d.gap z ≤ h.winningValue z := by
  rw [← covered_formulas h.hp hk h.root_pos h.root hr]
  have he := not_congr (h.contact_criterion hk hv hr)
  rw [not_not] at he
  rw [he]
  constructor
  · intro hh
    by_contra hn
    exact hh fun d hd hu => hn ⟨d,hd,hu.mono fun _ hz => le_of_not_gt hz⟩
  rintro ⟨d,hd,hm⟩ ho
  exact ho d hd (hm.mono fun _ hz => hz.not_gt)

end Switches

theorem global_switching_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 ≤ t)
    (hc : Target P K c) (hr : RightCover P K t) :
    ¬FiniteFormulas P K t ↔
      t ∈ valid P K ∧ ∃ h : Switches P K c t, ∀ d, contact P K d t → h.Overtakes d := by
  constructor
  · intro hi
    obtain ⟨ht',hv,he⟩ := global_location hp hk ht hr hi
    obtain ⟨h⟩ := switches_of_valid hp hk hc ht' he hv
    exact ⟨hv,h,(h.contact_criterion hk hv hr).mp hi⟩
  rintro ⟨hv,h,ho⟩
  exact h.must_switch hk hv hr ho

end Patterns.Weighted.CriticalOrder
