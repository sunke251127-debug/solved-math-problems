import Patterns.LocalRestore

/-!
# A second reduction of the two-interval statement

No single common cutoff for all rows, nor behavior of a tilt at
invalid points, enters the deduction. The hypotheses concern a
long subfamily, short finite contacts at valid points, and high
scores locally at each fixed short pattern length.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set

variable {P K : ℕ} {u v t : ℝ}

theorem base_empty (hp : 1 ≤ P) (hk : 1 ≤ K)
    (h : cap P K ⊆ longer P K) : returns (baseSet P K) = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨ht,a,ha,hl,hg⟩
  obtain ⟨x,hx,hx'⟩ := exists_between hl
  have hm := (cap_initial hp hk).down (ha.trans hx.le) hx'.le ht.1
  exact hg ⟨hx,hx'⟩ ⟨hm,h hm⟩

theorem base_unique (hp : 1 ≤ P) (hk : 1 ≤ K)
    (h : ∀ z ∈ cap P K, z ∈ longer P K ↔ z ≤ u ∨ v ≤ z)
    (ht : t ∈ returns (baseSet P K)) : t = v := by
  obtain ⟨ht,a,ha,hl,hg⟩ := ht
  have hm : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → y ∈ cap P K → x ∈ cap P K :=
    fun _ _ ha' h' hh' => (cap_initial hp hk).down ha' h' hh'
  rcases (h t ht.1).mp ht.2 with h'|h'
  · obtain ⟨x,hx,hx'⟩ := exists_between hl
    have he := hm (ha.trans hx.le) hx'.le ht.1
    exact (hg ⟨hx,hx'⟩ ⟨he,(h _ he).mpr (.inl (hx'.le.trans h'))⟩).elim
  apply h'.eq_or_lt.elim Eq.symm
  intro hv
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt hl hv)
  obtain ⟨ha',hv'⟩ := max_lt_iff.mp hx
  have he := hm (ha.trans ha'.le) hx'.le ht.1
  exact (hg ⟨ha',hx'⟩ ⟨he,(h _ he).mpr (.inr hv'.le)⟩).elim

theorem base_subsingleton (hp : 1 ≤ P) (hk : 1 ≤ K) (h : LongAlternative P K) :
    (returns (baseSet P K)).Subsingleton := by
  rcases h with h|⟨u,v,_,_,h⟩
  · rw [base_empty hp hk h]
    exact subsingleton_empty
  exact fun _ ht _ hw => (base_unique hp hk h ht).trans (base_unique hp hk h hw).symm

theorem two_intervals (hp : 1 ≤ P) (hu : P ≤ 55) (hk : 1 ≤ K)
    (hl : LongAlternative P K) (hs : ShortPass P K) (hh : HighSafe P K) :
    AtMostTwo (valid P K) :=
  transfer hp hk (subset_base hp hk hu) (left_pass hs) (hh.detection hp hk hu)
    (base_subsingleton hp hk hl)

theorem single (hp : 1 ≤ P) (hu : P ≤ 55) (hk : 1 ≤ K)
    (hl : cap P K ⊆ longer P K) (hs : ShortPass P K) (hh : HighSafe P K) :
    Initial (valid P K) := by
  have hi := no_new_return hp hk hu hs hh
  rw [base_empty hp hk hl] at hi
  exact (initial_iff (valid_closed hp hk) (fun _ hv => hv.1) (unit_valid hp hk)).mpr
    (subset_empty_iff.mp hi)

theorem return_iff (hp : 1 ≤ P) (hu : P ≤ 55) (hk : 1 ≤ K)
    (hs : ShortPass P K) (hh : HighSafe P K)
    (h₀ : 0 ≤ u) (h₁ : u < v)
    (hl : ∀ z ∈ cap P K, z ∈ longer P K ↔ z ≤ u ∨ v ≤ z) :
    t ∈ returns (valid P K) ↔ t = v ∧ v ∈ valid P K := by
  constructor
  · intro ht
    have he := base_unique hp hk hl (no_new_return hp hk hu hs hh ht)
    exact ⟨he,he ▸ ht.1⟩
  rintro ⟨rfl,hv⟩
  refine ⟨hv,u,h₀,h₁,?_⟩
  intro z hz hx
  obtain ⟨hc,he⟩ := subset_base hp hk hu hx
  exact ((hl z hc).mp he).elim hz.1.not_ge hz.2.not_ge

end Patterns.Weighted.LocalAxis
