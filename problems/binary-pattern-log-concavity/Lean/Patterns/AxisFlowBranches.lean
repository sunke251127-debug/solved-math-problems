import Patterns.AxisFlowTranslation

/-!
# Both kinds of branch have the same two mean bounds

For a single step the displacement lies between 0 and p.
For a double step the preceding interlacing gives the bounds
in reverse order at the two appropriate offsets.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p R n i a b s d : ℕ}

theorem DeepCore.band (h : DeepCore m p R n i) (hp : 1 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : DeepRoom p R n (i+1) a) (hs : s ≤ R) (hd : d ≤ p) :
    Panel s (freeMean (tier m p n i (a+p)) s) (freeMean (tier m p n i a) s)
      (((i:ℝ)+1)*p^2/4) (tier m p n i (a+d)) := by
  have hp' : 1 ≤ p := by omega
  have hb := ha.step le_rfl
  have hd' := ha.step (by omega : a+d ≤ a+p)
  have hw := (h.translate hp hr hi hb hs).2
  obtain ⟨_,hn,hc⟩ := h hd' hs
  have hu := (h.translate hp hr hi hd' hs).1
  have hl := (h.translate hp hr hi (a:=a+d) (d:=p-d)
    (ha.step (by omega)) hs).1
  rw [show a+d+(p-d) = a+p by omega] at hl
  refine panel_of_range (deep_pos m hp' hd' (by omega)) (deep_pos m hp' hd' (by omega))
    ?_ ?_ hw hn ?_
  · linarith only [hl,Nat.cast_nonneg (α:=ℝ) (p-d)]
  · linarith only [hu,Nat.cast_nonneg (α:=ℝ) d]
  · linarith only [hc]

theorem Core.band (h : Core m p R n i) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : Room p R n (i+1) a) (hs : s ≤ R) (hd : d ≤ p) :
    Panel s (freeMean (tier m p n i (a+p)) s) (freeMean (tier m p n i a) s)
      (((i:ℝ)+1)*p^2/4) (tier m p n i (a+d)) :=
  DeepCore.band (h.deep hp) (by omega) hr hi (ha.deep hp) hs hd

theorem DeepCore.ordinary (h : DeepCore m p R n i) (hp : 1 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : DeepRoom p R n (i+1) a) (hs : s ≤ R) :
    Panel s (freeMean (tier m p n i (a+p)) s) (freeMean (tier m p n i a) s)
      (((i:ℝ)+1)*p^2/4) (∑ t ∈ range p, tier m p n i (a+t+1)) := by
  apply panel_sum
  intro t ht
  rw [Nat.add_assoc]
  exact h.band hp hr hi ha hs (mem_range.mp ht)

theorem Core.ordinary (h : Core m p R n i) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (ha : Room p R n (i+1) a) (hs : s ≤ R) :
    Panel s (freeMean (tier m p n i (a+p)) s) (freeMean (tier m p n i a) s)
      (((i:ℝ)+1)*p^2/4) (∑ t ∈ range p, tier m p n i (a+t+1)) :=
  DeepCore.ordinary (h.deep hp) (by omega) hr hi (ha.deep hp) hs

theorem DeepCore.pair (h : DeepCore m p R n (i+1)) (ho : DeepCore m p R n i)
    (he : DeepExtension m p R n i) (hp : 1 ≤ p) (hr : 1 ≤ R) (hi : i+1 ≤ R)
    (ha : DeepRoom p R n (i+2) a) (hs : s ≤ R) :
    Panel s (freeMean (tier m p n (i+1) (a+p)) s) (freeMean (tier m p n (i+1) a) s)
      ((((i+1:ℕ):ℝ)+1)*p^2/4) (tier m p n i (a+p)) := by
  have hp' : 1 ≤ p := by omega
  have hb := ha.step le_rfl
  have hd := hb.fewer (by omega : i ≤ i+1)
  obtain ⟨_,hn,hc⟩ := ho hd hs
  have hw := (h.translate hp hr hi hb hs).2
  exact panel_of_range (deep_pos m hp' hd (by omega)) (deep_pos m hp' hd (by omega))
    (he.bounds hp' hb hs).2 (he.bounds hp' (ha.fewer (by omega : i+1 ≤ i+2)) hs).1 hw
    hn (by rw [Nat.cast_add,Nat.cast_one]; linarith only [hc,sq_nonneg (p:ℝ)])

theorem Core.pair (h : Core m p R n (i+1)) (ho : Core m p R n i)
    (he : Extension m p R n i) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i+1 ≤ R)
    (ha : Room p R n (i+2) a) (hs : s ≤ R) :
    Panel s (freeMean (tier m p n (i+1) (a+p)) s) (freeMean (tier m p n (i+1) a) s)
      ((((i+1:ℕ):ℝ)+1)*p^2/4) (tier m p n i (a+p)) :=
  DeepCore.pair (h.deep hp) (ho.deep hp) he.deep (by omega) hr hi (ha.deep hp) hs

end Patterns.Weighted.AxisFlow
