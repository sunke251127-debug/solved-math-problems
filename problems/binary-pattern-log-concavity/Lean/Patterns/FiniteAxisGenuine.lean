import Patterns.FiniteAxisMonotone

/-!
# True returns that a length bound can distinguish

Tag a genuine return when a word of length at most M fails somewhere
in its preceding gap. Enlarging M or the horizon preserves every tag.
A single bound suffices for any finite collection of returns.
-/

noncomputable section
namespace Patterns.Weighted.FiniteAxis
open Axis Joint LocalAxis Set Filter

def genuine (P K M : ℕ) (U : ℝ) :=
  {t | t ≤ U ∧ t ∈ valid P K ∧ ∃ x : ℝ, 0 ≤ x ∧ x < t ∧
    boundedFailure P K M x ∧ Ioo x t ⊆ (valid P K)ᶜ}

variable {P K M N L : ℕ} {x t u U V : ℝ}

theorem passes (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : t ∈ valid P K) (N : ℕ) :
    ¬boundedFailure P K N t := by
  rintro ⟨c,_,hf⟩
  exact invalid hp hk hf ht

theorem genuine_subset (P K M : ℕ) (U : ℝ) :
    genuine P K M U ⊆ returns (valid P K) := by
  rintro t ⟨_,ht,x,hx,hxt,_,hh⟩
  exact ⟨ht,x,hx,hxt,hh⟩

theorem genuine_mono (P K : ℕ) (hl : M ≤ L) (hu : U ≤ V) :
    genuine P K M U ⊆ genuine P K L V := by
  rintro t ⟨ht,he,x,hx,hxt,hf,hh⟩
  exact ⟨ht.trans hu,he,x,hx,hxt,extend_failure hl hf,hh⟩

theorem genuine_iff (hp : 1 ≤ P) (hk : 1 ≤ K) :
    t ∈ returns (valid P K) ↔ ∀ᶠ M : ℕ in atTop, t ∈ genuine P K M M := by
  constructor
  · rintro ⟨he,x,hx,hxt,hh⟩
    obtain ⟨a,ha,hat⟩ := exists_between hxt
    obtain ⟨c,hc,h⟩ := witness_open hp hk (hx.trans ha.le) (hh ⟨ha,hat⟩)
    obtain ⟨L,hL⟩ := exists_nat_ge t
    filter_upwards [eventually_ge_atTop L,eventually_ge_atTop c.n] with M hl hn
    exact ⟨hL.trans (Nat.cast_le.mpr hl),he,a,hx.trans ha.le,hat,⟨c,hn,hc,h.self_of_nhds⟩,
      fun _ hz => hh ⟨ha.trans hz.1,hz.2⟩⟩
  intro h
  obtain ⟨M,hm⟩ := h.exists
  exact genuine_subset _ _ _ _ hm

theorem genuine_least (hp : 1 ≤ P) (hk : 1 ≤ K) (hx : 0 ≤ x)
    (hf : boundedFailure P K M x) (hv : ∃ b ∈ Icc x U, b ∈ valid P K) :
    ∃ t ∈ genuine P K M U, IsLeast (valid P K ∩ Ici x) t ∧ x < t := by
  obtain ⟨b,hb,he⟩ := hv
  have hs := (valid_closed hp hk).inter (isClosed_Ici (a:=x))
  let t := sInf (valid P K ∩ Ici x)
  have ht : IsLeast (valid P K ∩ Ici x) t :=
    hs.isLeast_csInf ⟨b,he,hb.1⟩ ⟨x,fun _ h => h.2⟩
  have hx' : x < t := (show x ≤ t from ht.1.2).lt_of_ne fun h =>
    passes hp hk (h.symm ▸ ht.1.1) M hf
  exact ⟨t,⟨(ht.2 ⟨he,hb.1⟩).trans hb.2,ht.1.1,x,hx,hx',hf,
    fun _ h hz => h.2.not_ge (ht.2 ⟨hz,h.1.le⟩)⟩,ht,hx'⟩

theorem represented (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : M ≤ N)
    (ht : t ∈ genuine P K M U) :
    ∃ s ∈ marks P K M N U, s ≤ t ∧ ∀ u ∈ genuine P K M U, s ≤ u → t ≤ u := by
  obtain ⟨ht,he,x,hx,hxt,hf,hh⟩ := ht
  obtain ⟨s,hs,hxs,hst,_⟩ := next_mark hp hk hl hx hxt ht hf (passes hp hk he N)
  exact ⟨s,hs,hst,fun u hu hsu =>
    le_of_not_gt fun hut => hh ⟨hxs.trans_le hsu,hut⟩ hu.2.1⟩

theorem genuine_finite_le (hp : 1 ≤ P) (hk : 1 ≤ K) (hl : M ≤ N) (U : ℝ) :
    (genuine P K M U).Finite ∧ (genuine P K M U).ncard ≤ (marks P K M N U).ncard := by
  classical
  choose! g hg using fun t ht => represented (U:=U) (t:=t) hp hk hl ht
  have hm : MapsTo g (genuine P K M U) (marks P K M N U) := fun _ ht => (hg _ ht).1
  have hi : InjOn g (genuine P K M U) := by
    intro t ht u hu he
    exact le_antisymm ((hg t ht).2.2 u hu (he.le.trans (hg u hu).2.1))
      ((hg u hu).2.2 t ht (he.ge.trans (hg t ht).2.1))
  have hf := marks_finite hp hk hl U
  exact ⟨Finite.of_injOn hm hi hf,ncard_le_ncard_of_injOn g hm hi hf⟩

end Patterns.Weighted.FiniteAxis
