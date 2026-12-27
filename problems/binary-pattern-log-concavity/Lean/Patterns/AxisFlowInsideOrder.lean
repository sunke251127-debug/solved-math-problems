import Patterns.AxisFlowInsideWalk

/-!
# Interlacing with a half-width loss at every slot

The upper comparison at i+1 uses the lower comparison
at i. The lower comparison uses the preceding upper
comparison shifted by p. The reserve loses exactly p
per two slots and never pays for a full-width walk twice.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

theorem ordinary_mix (m : Model Z) (p n i a s : ℕ) :
    firstMoment (tier m p n (i+2) a) s =
      firstMoment (walk m p n (i+1) a) s+m.z*firstMoment (tier m p n i (a+p)) s := by
  unfold firstMoment
  rw [expand_two]
  ring

theorem Inside.extend_up (h : Inside p n (i+3) a s)
    (m : Model Z) (hb : m.boundary=0) (hp : 55 ≤ p) (hs : 256 ≤ s) (hi : i+2 ≤ s+4)
    (hl : atOrder m p n s i (a+p) ≤ atOrder m p n s (i+1) a) :
    atOrder m p n s (i+2) a ≤ atOrder m p n s (i+1) a := by
  have hg := (((h.fewer (by omega : i+2 ≤ i+3)).pair).positive m hb hp hs (by omega)).2
  have hk := ((h.fewer (by omega : i+2 ≤ i+3)).positive m hb hp hs hi).2
  have hw := (h.walk_span m hb hp hs (by omega : i+1 ≤ s+4)).2
  have hh := mul_le_mul_of_nonneg_right hl hg.le
  unfold atOrder at hh ⊢
  rw [mean_mul hg] at hh
  apply le_of_mul_le_mul_right _ hk
  rw [mean_mul hk,ordinary_mix,expand_two m p n i a (s+1)]
  unfold atOrder at hw
  linarith only [hw,mul_le_mul_of_nonneg_left hh m.hz]

theorem Inside.extend_down (h : Inside p n (i+3) a s)
    (m : Model Z) (hb : m.boundary=0) (hp : 55 ≤ p) (hs : 256 ≤ s) (hi : i+2 ≤ s+4)
    (hl : atOrder m p n s (i+1) (a+p) ≤ atOrder m p n s i (a+p)) :
    atOrder m p n s (i+1) (a+p) ≤ atOrder m p n s (i+2) a := by
  have hg := ((h.fewer (by omega : i+2 ≤ i+3)).pair.positive m hb hp hs (by omega)).2
  have hk := ((h.fewer (by omega : i+2 ≤ i+3)).positive m hb hp hs hi).2
  have hw := (h.walk_span m hb hp hs (by omega : i+1 ≤ s+4)).1
  have hh := mul_le_mul_of_nonneg_right hl hg.le
  unfold atOrder at hh ⊢
  rw [mean_mul hg] at hh
  apply le_of_mul_le_mul_right _ hk
  rw [mean_mul hk,ordinary_mix,expand_two m p n i a (s+1)]
  unfold atOrder at hw
  linarith only [hw,mul_le_mul_of_nonneg_left hh m.hz]

theorem middle_order (m : Model Z) (hb : m.boundary=0) (hp : 55 ≤ p)
    (hs : 256 ≤ s) (hi : i+1 ≤ s+4) :
    (∀ a, Inside p n (i+2) a s → atOrder m p n s (i+1) a ≤ atOrder m p n s i a) ∧
    (∀ a, Inside p n (i+3) a s → atOrder m p n s i (a+p) ≤ atOrder m p n s (i+1) a) := by
  induction i with
  | zero =>
    exact ⟨fun _ h => (h.first m hb hp hs).2,fun _ h =>
      ((h.fewer (by decide : 2 ≤ 0+3)).first m hb hp hs).1⟩
  | succ i ih =>
    obtain ⟨hu,hl⟩ := ih (by omega)
    constructor
    · exact fun a h => h.extend_up m hb hp hs hi (hl a h)
    intro a h
    exact (h.fewer (by omega : i+3 ≤ i+1+3)).extend_down m hb hp hs hi (hu (a+p) h.pair)

end Patterns.Weighted.AxisFlow
