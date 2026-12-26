import Patterns.LocalMinimum
import Patterns.LocalPieces

/-!
# Applying one rectangle to the axis, to escapes and to ties

A rectangle that controls the value also detects failures, controls
every optimizer, and controls *all* violations near an escaping root.
The last assertion uses the bounded improving length in Rectangle.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

variable {P K B : ℕ} {t : ℝ}

theorem Rectangles.near (h : Rectangles P K) (ht : 1 ≤ t) :
    ∃ B, ∀ᶠ z in 𝓝[>] t, Rectangle P K B z := by
  have hl := lt_add_of_pos_right t zero_lt_one
  obtain ⟨B,hB⟩ := h (t+1) (ht.trans hl.le)
  refine ⟨B,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hl] with z hz
  exact hB z ⟨ht.trans hz.1.le,hz.2.le⟩

theorem Rectangles.right (h : Rectangles P K) (ht : 1 ≤ t) : RightCover P K t := by
  obtain ⟨B,hB⟩ := h.near ht
  exact ⟨_,box_finite P K (B+2),fun _ hc => hc.1,hB.mono fun _ hz => hz.cover⟩

theorem Rectangles.winners (h : Rectangles P K) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (ht : 1 ≤ t) : Turning.BoundedWinners P K t := by
  obtain ⟨B,hB⟩ := h.near ht
  refine ⟨B,?_⟩
  filter_upwards [hB,self_mem_nhdsWithin] with z hz hm c hc
  exact hz.winner hp hk (zero_le_one.trans (ht.trans (show t < z from hm).le)) hc

theorem Rectangles.failures (h : Rectangles P K) (ht : 1 ≤ t) (he : escapes P K t) :
    Turning.Bounded P K t := by
  obtain ⟨B,hB⟩ := h.near ht
  refine ⟨B,?_⟩
  filter_upwards [hB,he B] with z hz hh c hc
  rcases hz c hc.1 hc.2.1 hc.2.2.le with h'|⟨d,hd,_,_,hn,hi,hg⟩
  · exact h'
  exact (hn.not_gt (hh.2 d ⟨hd,hi,hg.trans hc.2.2⟩)).elim

theorem Rectangles.detects (h : Rectangles P K) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    DetectsBoth P K := by
  intro s t _ hh
  have ht := hh.one hp hk
  have hl := lt_add_of_pos_right t zero_lt_one
  obtain ⟨B,hB⟩ := h (t+1) (ht.trans hl.le)
  refine ⟨B,?_⟩
  have hm : ∀ᶠ z in s.near t, z < t+1 :=
    (show ∀ᶠ z in 𝓝 t, z < t+1 from gt_mem_nhds hl).filter_mono (s.le t)
  apply (hh.and_eventually hm).mono
  rintro z ⟨⟨hz,hx⟩,he⟩
  have hs : 1 < z := lt_of_not_ge fun h' => hx (unit_valid hp hk ⟨hz.1,h'⟩)
  obtain ⟨c,hc⟩ := (failure_iff hp hk hz.1).mp hx
  exact ⟨hz,(hB z ⟨hs.le,he.le⟩).detect (c:=c) hc⟩

theorem Rectangles.two_intervals (h : Rectangles P K) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hu : P ≤ 55) (hl : LongAlternative P K) (hs : ShortPass P K) :
    AtMostTwo (valid P K) := by
  have hd := detected_returns hp hk (h.detects hp hk .left)
  exact transfer hp hk (subset_base hp hk hu) (left_pass hs)
    (fun t ht _ => hd t ht) (base_subsingleton hp hk hl)

end Patterns.Weighted.LocalAxis
