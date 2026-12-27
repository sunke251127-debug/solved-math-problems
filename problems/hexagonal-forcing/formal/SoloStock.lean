import Bank6
import FrameSound

/-! Feed the 128 one-region candidates, checked directly on their
cells, to the same invariant test as the two and three region lists. -/
namespace Hex.Honey.Grow
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem Witnesses.sound {T : Shelf} {k n : ℕ} (a : Witnesses T k n)
    (l : ∀ r ∈ T, r.cells.length=H k) : SoundStock k (stock T) := by
  intro B m
  obtain ⟨r,u,rfl⟩ := List.mem_map.mp m
  have v := (a.each _ u).1
  exact ⟨v,(Multiset.toFinset_card_eq_card_iff_nodup (m:=(r.cells : Multiset Pt))).mp
    (v.2.2.2.trans (l _ u).symm)⟩

namespace SoloStock
def family := stock bank6

theorem valid : SoundStock 6 family :=
  bank6_ok.sound (by rw [formula];decide +kernel)

end SoloStock
end Hex.Honey.Grow
