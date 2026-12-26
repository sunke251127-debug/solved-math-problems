import Patterns.JointCells

/-!
# One-sided tests for a finite center

A positive weight has two approaches. On each open side, any test
given by a finite subdivision has a constant truth value close to
the weight. No test at the cutting point itself is discarded.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set Filter Topology

theorem pieces_left {p : ℝ → Prop} {t : ℝ} (h : Pieces p) (ht : 0 < t) :
    (∀ᶠ z in 𝓝[<] t, p z) ∨ ∀ᶠ z in 𝓝[<] t, ¬p z := by
  obtain ⟨s,hs,_,hc⟩ := h
  have he : (s \ {t})ᶜ ∈ 𝓝[<] t := mem_nhdsWithin_of_mem_nhds
    ((hs.diff.isClosed.isOpen_compl).mem_nhds (by simp))
  obtain ⟨u,hu,hh⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (inter_mem he
    (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)))
  have hp : Ioo u t ⊆ Ioi 0 := fun _ hz => (hh hz).2
  have hm (z : ℝ) (hz : z ∈ Ioo u t) : z ∉ s :=
    fun h => (hh hz).1 ⟨h,hz.2.ne⟩
  obtain ⟨a,h₁,h₂⟩ := exists_between (show u < t from hu)
  have h' := hc _ isPreconnected_Ioo hp hm a ⟨h₁,h₂⟩
  by_cases ha : p a
  · exact .inl (eventually_of_mem (Ioo_mem_nhdsLT hu) fun z hz => (h' z hz).mp ha)
  · exact .inr (eventually_of_mem (Ioo_mem_nhdsLT hu) fun z hz => mt (h' z hz).mpr ha)

inductive Side where
  | left
  | right

namespace Side

def near (s : Side) (t : ℝ) : Filter ℝ :=
  match s with
  | left => 𝓝[<] t
  | right => 𝓝[>] t

variable {t : ℝ} {s : Side} {p : ℝ → Prop}

instance (s : Side) (t : ℝ) : (s.near t).NeBot := by
  cases s <;> simp only [near] <;> infer_instance

theorem le (s : Side) (t : ℝ) : s.near t ≤ 𝓝 t := by
  cases s <;> exact nhdsWithin_le_nhds

theorem ne (s : Side) (t : ℝ) : ∀ᶠ z in s.near t, z ≠ t := by
  cases s with
  | left => exact eventually_of_mem self_mem_nhdsWithin fun _ hz => (show _ < t from hz).ne
  | right => exact eventually_of_mem self_mem_nhdsWithin fun _ hz => (show t < _ from hz).ne'

theorem constant (s : Side) (h : Pieces p) (ht : 0 < t) :
    (∀ᶠ z in s.near t, p z) ∨ ∀ᶠ z in s.near t, ¬p z := by
  cases s with
  | left => exact pieces_left h ht
  | right => exact h.right ht.le

theorem stabilize (h : Pieces p) (ht : 0 < t) (hf : ∃ᶠ z in s.near t, p z) :
    ∀ᶠ z in s.near t, p z :=
  (s.constant h ht).resolve_right hf

theorem combine (h : p t) (hl : ∀ᶠ z in left.near t, p z)
    (hr : ∀ᶠ z in right.near t, p z) : ∀ᶠ z in 𝓝 t, p z := by
  obtain ⟨a,ha,ha'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hl
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  filter_upwards [Ioo_mem_nhds ha hb] with z hz
  rcases lt_trichotomy z t with hl|rfl|hr
  · exact ha' ⟨hz.1,hl⟩
  · exact h
  exact hb' ⟨hr,hz.2⟩

end Side
end Patterns.Weighted.LocalAxis
