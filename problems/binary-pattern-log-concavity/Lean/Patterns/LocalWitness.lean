import Patterns.LocalSide
import Patterns.LocalUniform
import Patterns.ContactFinite

/-!
# A recurrent bounded column forces a single finite witness

The cap is the set where the first correction permits validity.
Assume only that some nearby violations inside this cap recur with
bounded pattern lengths and scores. Word lengths are unrestricted.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

def Bad (P K : ℕ) (s : Side) (t : ℝ) :=
  ∃ᶠ z in s.near t, z ∈ cap P K ∧ z ∉ valid P K

def Recurs (P K : ℕ) (s : Side) (t : ℝ) :=
  ∃ B : ℕ, ∃ᶠ z in s.near t, z ∈ cap P K ∧
    ∃ c : Center, c.p ≤ B ∧ c.k ≤ B ∧ fails P K c z

def Crossing (P K : ℕ) (s : Side) (t : ℝ) (c : Center) :=
  contact P K c t ∧ ∀ᶠ z in s.near t, fails P K c z

/-- A local condition only at valid points with failures on the chosen side. -/
def Detection (P K : ℕ) (s : Side) :=
  ∀ t ∈ valid P K, Bad P K s t → Recurs P K s t

variable {P K B : ℕ} {s : Side} {t z : ℝ} {c : Center}

theorem invalid (hp : 1 ≤ P) (hk : 1 ≤ K) (hf : fails P K c z) : z ∉ valid P K :=
  fun hv => hf.2.2.not_ge ((valid_iff hp hk hv.1).mp hv c hf.1 hf.2.1)

theorem Bad.one (h : Bad P K s t) (hp : 1 ≤ P) (hk : 1 ≤ K) : 1 ≤ t := by
  by_contra! ht
  obtain ⟨z,⟨hz,hx⟩,he⟩ := (h.and_eventually
    ((show ∀ᶠ z in 𝓝 t, z < 1 from gt_mem_nhds ht).filter_mono (s.le t))).exists
  exact hx (unit_valid hp hk ⟨hz.1,he.le⟩)

theorem Recurs.bad (h : Recurs P K s t) (hp : 1 ≤ P) (hk : 1 ≤ K) : Bad P K s t := by
  obtain ⟨_,hf⟩ := h
  apply hf.mono
  rintro _ ⟨hz,c,_,_,hc⟩
  exact ⟨hz,invalid hp hk hc⟩

theorem contact_of_side (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t) (hv : t ∈ valid P K)
    (hf : ∃ᶠ z in s.near t, fails P K c z) : contact P K c t := by
  have h : ∃ᶠ z in 𝓝 t, fails P K c z := hf.filter_mono (s.le t)
  obtain ⟨z,⟨hc,hi,_⟩,hz⟩ := (h.and_eventually (lt_mem_nhds ht)).exists
  have hi' := (c.row_transfer c.k hz.le ht).2 hi
  have hl := (valid_iff hp hk ht.le).mp hv c hc hi'
  refine ⟨hc,hi',(hl.eq_of_not_lt ?_).symm⟩
  intro he
  have hh := (reference_continuousAt P K ht.le).eventually_lt (c.gap_continuousAt hi') he
  obtain ⟨_,⟨_,_,hg⟩,hg'⟩ := (h.and_eventually hh).exists
  exact hg.asymm hg'

theorem witness (hp : 1 ≤ P) (hk : 1 ≤ K) (hv : t ∈ valid P K)
    (hf : ∃ᶠ z in s.near t, z ∈ cap P K ∧
      ∃ c : Center, c.p ≤ B ∧ c.k ≤ B ∧ fails P K c z) :
    ∃ c : Center, c.p ≤ B ∧ c.k ≤ B ∧ Crossing P K s t c := by
  have ht := zero_lt_one.trans_le ((show Recurs P K s t from ⟨B,hf⟩).bad hp hk |>.one hp hk)
  obtain ⟨N,hN⟩ := bounded_near hp hk hv B
  have hh : ∃ᶠ z in s.near t, ∃ c ∈ box P K N, c.p ≤ B ∧ c.k ≤ B ∧ fails P K c z := by
    apply (hf.and_eventually (hN.filter_mono (s.le t))).mono
    rintro z ⟨⟨hz,c,hp',hk',hc⟩,hn⟩
    exact ⟨c,hn hz c hp' hk' hc,hp',hk',hc⟩
  obtain ⟨c,_,h⟩ := (frequently_exists_finite (box_finite P K N)).mp hh
  obtain ⟨_,hp',hk',_⟩ := h.exists
  have hc := h.mono fun _ hx => hx.2.2
  exact ⟨c,hp',hk',contact_of_side hp hk ht hv hc,Side.stabilize (fails_pieces P K c) ht hc⟩

theorem Recurs.crossing (h : Recurs P K s t) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hv : t ∈ valid P K) : ∃ c, Crossing P K s t c := by
  obtain ⟨_,hf⟩ := h
  obtain ⟨c,_,_,hc⟩ := witness hp hk hv hf
  exact ⟨c,hc⟩

theorem Recurs.algebraic (h : Recurs P K s t) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hv : t ∈ valid P K) : IsAlgebraic ℚ t ∧ 1 < t := by
  obtain ⟨_,hh,_⟩ := h.crossing hp hk hv
  exact ⟨hh.algebraic hp hk hv.1,hh.above_one hp hk hv.1⟩

end Patterns.Weighted.LocalAxis
