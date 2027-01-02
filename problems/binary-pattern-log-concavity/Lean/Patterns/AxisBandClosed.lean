import Patterns.RayWinners
import Patterns.LongPatternStable
import Patterns.LocalReturns
import Patterns.LocalSplit
import Patterns.ScoreTwoStrict

/-!
# Closed score bands and exact attainment at a failure

The score ceiling J leaves the pattern length and the word length
unrestricted. On the first-order cap, every violation is witnessed
by a center minimizing the gap in the entire band.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Joint LocalAxis LongPattern LastShift CriticalOrder Filter Set Topology

variable {P K J N : ℕ} {s : Side} {a b t z : ℝ} {c : Center}

theorem closed (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    IsClosed (LongPattern.window P K J) := by
  refine isClosed_iff_frequently.mpr ?_
  intro z h
  have hz : z ∈ Ici (0:ℝ) :=
    isClosed_iff_frequently.mp isClosed_Ici z (h.mono fun _ hx => hx.1)
  apply (window_iff hp hk hj hz).mpr
  intro c hc hi hb
  by_contra! hg
  have hh := ((c.continuous_row _).continuousAt.eventually (lt_mem_nhds hb)).and
    ((c.gap_continuousAt hb).eventually_lt (reference_continuousAt P K hz) hg)
  obtain ⟨w,hw,hs,hl⟩ := (h.and_eventually hh).exists
  exact hl.not_ge ((window_iff hp hk hj hw.1).mp hw c hc hi hs)

theorem last_pass {S : Set ℝ} (hs : IsClosed S) (ha : a ∈ S)
    (hab : a < b) (hb : b ∉ S) :
    ∃ t ∈ S, a ≤ t ∧ t < b ∧ Ioo t b ⊆ Sᶜ := by
  have hc := hs.inter (isClosed_Iic (a:=b))
  have hh : IsGreatest (S ∩ Iic b) (sSup (S ∩ Iic b)) :=
    hc.isGreatest_csSup ⟨a,ha,hab.le⟩ ⟨b,fun _ h => h.2⟩
  have hl := (show sSup (S ∩ Iic b) ≤ b from hh.1.2).lt_of_ne
    (fun he => hb (he ▸ hh.1.1))
  refine ⟨_,hh.1.1,hh.2 ⟨ha,hab.le⟩,hl,?_⟩
  intro x hx h
  exact hx.1.not_ge (hh.2 ⟨h,hx.2.le⟩)

theorem minimum (hz : 0 ≤ z) (h : Complete P K J N z)
    (hf : z ∉ LongPattern.window P K J) :
    ∃ c ∈ LongPattern.list P K J N, fails P K c z ∧ bandBest P K J c z := by
  obtain ⟨y,hy,hl,_⟩ := h
  have he : y < reference P K z :=
    (hl.2 (mem_insert _ _)).lt_of_ne fun h' => hf ⟨hz,h' ▸ hy⟩
  rcases hl.1 with rfl|⟨d,⟨hd,hb⟩,rfl⟩
  · exact (he.ne rfl).elim
  exact ⟨d,hd,⟨hd.1.1,hb,he⟩,hd.2,hd.1.1,hb,⟨d,hd.1.1,hd.2,hb,rfl⟩,hy.1⟩

theorem at_edge (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) (hv : t ∈ LongPattern.window P K J) (hi : c.k ≤ J)
    (hf : ∃ᶠ z in s.near t, fails P K c z) : contact P K c t := by
  have h : ∃ᶠ z in 𝓝 t, fails P K c z := hf.filter_mono (s.le t)
  obtain ⟨z,⟨hc,hb,_⟩,hz⟩ := (h.and_eventually (lt_mem_nhds ht)).exists
  have hs := (c.row_transfer c.k hz.le ht).2 hb
  have hl := (window_iff hp hk hj ht.le).mp hv c hc hi hs
  refine ⟨hc,hs,(hl.eq_of_not_lt ?_).symm⟩
  intro he
  have hh := (reference_continuousAt P K ht.le).eventually_lt (c.gap_continuousAt hs) he
  obtain ⟨_,⟨_,_,hg⟩,hg'⟩ := (h.and_eventually hh).exists
  exact hg.asymm hg'

end Patterns.Weighted.AxisBand
