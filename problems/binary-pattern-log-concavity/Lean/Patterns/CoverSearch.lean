import Patterns.CoverAxis
import Patterns.RayContacts

/-!
# All values and all finite winners at a given weight

The integer table itself may change with z. Its size and the
pattern length are uniformly bounded. At valid weights, the
reference and any finite center can agree only at a finite set
of pairs, including the two orientations and the split.
-/

noncomputable section
namespace Patterns.Weighted.Cover
open Axis Joint LongPattern LastShift Set

variable {P K J : ℕ} {z : ℝ}

theorem Global.search (h : Global P K J) (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    ∃ y, IsLeast (Uniform.valuesAt P K J (Uniform.bound P K J) z) y ∧
      IsGLB (values P K z) y ∧
      ∀ c, optimizer P K c z → c ∈ IntegerSearch.table P K J (Uniform.bound P K J) z := by
  obtain ⟨y,hl,he,hs⟩ := Uniform.search hp hk h.1 hz
  have hy := (h.2 z hz).glb.mp he
  refine ⟨y,hl,hy,fun c hc => ?_⟩
  exact hs ⟨hc.1,(h.pattern hp hk hz hc).2,hc.2.1,hc.2.2.isGLB.unique hy⟩

theorem Global.count (h : Global P K J) (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    {c : Center | optimizer P K c z}.Finite ∧
    {c : Center | optimizer P K c z}.ncard ≤ budget J (Uniform.bound P K J) := by
  have he : {c : Center | c.k ≤ J ∧ optimizer P K c z} = {c : Center | optimizer P K c z} :=
    Set.ext fun c => ⟨fun hc => hc.2,fun hc => ⟨(h.pattern hp hk hz hc).2,hc⟩⟩
  have hh := Uniform.global_count hp hk J hz
  change {c : Center | c.k ≤ J ∧ optimizer P K c z}.Finite ∧
    {c : Center | c.k ≤ J ∧ optimizer P K c z}.ncard ≤ budget J (Uniform.bound P K J) at hh
  rwa [he] at hh

theorem Global.contacts (h : Global P K J) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    {x : ℝ × Center | x.1 ∈ valid P K ∧ contact P K x.2 x.1}.Finite := by
  apply (Ray.finite_pairs hp hk J).subset
  rintro ⟨z,c⟩ ⟨hv,hc⟩
  have ho : optimizer P K c z :=
    ⟨hc.1,hc.2.1,⟨c,hc.1,hc.2.1,rfl⟩,by rw [hc.2.2]; exact hv.2.1⟩
  exact ⟨hv,(h.pattern hp hk hv.1 ho).2,hc⟩

theorem Global.validity (h : Global P K J) :
    valid P K = LongPattern.window P K J := by
  ext z
  by_cases hz : 0 ≤ z
  · exact (h.2 z hz).valid_iff
  exact iff_of_false (fun hh => hz hh.1) (fun hh => hz hh.1)

theorem Global.test (h : Global P K J) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    ∃ N, ∀ z : ℝ, z ∈ valid P K ↔ WindowTest P K J N z := by
  rw [h.validity]
  exact Ray.test hp hk h.1

theorem Global.pieces (h : Global P K J) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    Pieces (fun z => z ∈ valid P K) := by
  rw [h.validity]
  exact Ray.pieces hp hk h.1

end Patterns.Weighted.Cover
