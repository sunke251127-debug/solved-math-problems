import Patterns.TurningSeparation

/-!
# From bounded columns to a single direction and score

Bounded failure columns suffice for every failing length. There is a
weaker version for a selection of the failures, for example only the
global optimizers. Neither bound restricts the word length.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Axis Filter Topology Set

def Bounded (P K : ℕ) (t : ℝ) : Prop :=
  ∃ B : ℕ, ∀ᶠ z in 𝓝[>] t, ∀ c, fails P K c z → c.p ≤ B ∧ c.k ≤ B

def BoundedWinners (P K : ℕ) (t : ℝ) : Prop :=
  ∃ B : ℕ, ∀ᶠ z in 𝓝[>] t, ∀ c, optimizer P K c z → c.p ≤ B ∧ c.k ≤ B

variable {P K N : ℕ} {t z : ℝ} {c : Center}

theorem in_box (hf : c.fits P K) (hp : c.p ≤ N) (hk : c.k ≤ N) :
    resize c (N+2) (by omega) ∈ box P K (N+2) :=
  ⟨hf,le_rfl,Nat.add_le_add_right hp 2,show c.k ≤ 2*(N+2) by omega⟩

theorem restricted (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 1 ≤ t) (he : escapes P K t)
    (B N : ℕ) :
    ∀ᶠ z in 𝓝[>] t, ∀ c, fails P K c z → c.p ≤ B → c.k ≤ B →
      Target P K c ∧ N ≤ c.n := by
  filter_upwards [only_target hp hk ht he (box_finite P K (B+2)) (fun _ h => h.1) N] with z hz
  intro c hc hp hk
  let d := resize c (B+2) (by omega)
  obtain ⟨hd,hn⟩ := hz d (in_box hc.1 hp hk) c.n c.hn hc.2.1 hc.2.2
  exact ⟨⟨hd.base,hd.start,hd.length,hd.score⟩,hn⟩

theorem optimizer_fails (ho : optimizer P K c z) (hx : ∃ e, fails P K e z) :
    fails P K c z := by
  obtain ⟨e,he,hi,hg⟩ := hx
  exact ⟨ho.1,ho.2.1,(ho.2.2.2 ⟨e,he,hi,rfl⟩).trans_lt hg⟩

theorem Bounded.cover (h : Bounded P K t) : RightCover P K t := by
  obtain ⟨B,hB⟩ := h
  refine ⟨_,box_finite P K (B+2),fun _ h => h.1,?_⟩
  filter_upwards [hB] with z hz
  intro c hc
  obtain ⟨hp,hk⟩ := hz c hc
  exact ⟨_,in_box hc.1 hp hk,c.n,c.hn,hc.2.1,le_rfl⟩

theorem Bounded.winners (h : Bounded P K t) (he : escapes P K t) : BoundedWinners P K t := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_⟩
  filter_upwards [hB,he 0] with z hz hx c hc
  exact hz c (optimizer_fails hc hx.1)

theorem Bounded.all (h : Bounded P K t) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (ht : 1 ≤ t) (he : escapes P K t) (N : ℕ) :
    ∀ᶠ z in 𝓝[>] t, ∀ c, fails P K c z → Target P K c ∧ N ≤ c.n := by
  obtain ⟨B,hB⟩ := h
  filter_upwards [hB,restricted hp hk ht he B N] with z hz h c hc
  exact h c hc (hz c hc).1 (hz c hc).2

theorem BoundedWinners.all (h : BoundedWinners P K t) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (ht : 1 ≤ t) (he : escapes P K t) :
    ∀ᶠ z in 𝓝[>] t, ∀ c, optimizer P K c z → Target P K c := by
  obtain ⟨B,hB⟩ := h
  filter_upwards [hB,he 0,restricted hp hk ht he B 0] with z hz hx h c hc
  exact (h c (optimizer_fails hc hx.1) (hz c hc).1 (hz c hc).2).1

end Patterns.Weighted.Turning
