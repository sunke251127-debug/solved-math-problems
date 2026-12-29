import PricePair
import PathWords

/-! Read the fee pair in either direction on an actual three-region system. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k d e : ℕ}
set_option maxHeartbeats 1600000

theorem price_reading (g : 7≤k) (l : k≤10) (a : Optimal D.A k)
    (s : ∀ i, D.PathSite i) (p : D.PricePair d e) :
    D.Reading ((k-3)/4) [d,e] := by
  obtain ⟨j,i,r,t,u,b,m,n,o,f,h⟩ := p
  have A := D.area_count_flat (by omega) a fun i => (s i).flat
  have x := m.sep
  have y := n.sep
  have z : i≠r := by
    rintro rfl
    have w : t=u := singleton_inj.mp (m.own.symm.trans n.own)
    exact o (congrArg (fun v : D.Gate => D.hue v.val) w)
  have u₀ : D.fee j=0 := by simpa [b] using (s j).kind
  have v : [i,j,r].Nodup := by simp [x,z,Ne.symm y]
  refine ⟨[i,j,r],⟨v,?_,?_,?_⟩,?_⟩
  · apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,List.toFinset_card_of_nodup v]
    simp only [List.length_cons,List.length_nil]
    omega
  · simp only [List.length_cons,List.length_nil]
    omega
  · refine List.isChain_cons_cons.mpr ⟨⟨x,t,by simp [m.own],m.joint⟩,?_⟩
    exact List.isChain_cons_cons.mpr ⟨⟨y.symm,u,n.joint,by simp [n.own]⟩,by simp⟩
  simp [List.intersperse_cons₂,u₀,f.fee_eq,h.fee_eq]

end Hex.Honey.World
