import PriceReading
import Labels

/-! Recognize the two terminal fees using the spectral law alone. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k d e : ℕ}
set_option maxHeartbeats 1600000

open Radial Charge
variable (C : HeavyTables) (T : DefectTables) (s : SingleSix)
include C T s

theorem pair_read_iff (g : 7≤k) (l : k≤10) (a : JointOptimal D.A k) :
    D.PricePair d e ↔ D.Reading ((k-3)/4) [d,e] := by
  have b := (D.joint_sites_of C T g a.1).mp a
  refine ⟨D.price_reading g l a.1 b,?_⟩
  intro z
  obtain ⟨i,j,_,_,h⟩ := D.one_hub_pair g l a.1 b
  have y := D.price_reading g l a.1 b h
  have u := ((family_of C T s g).classify D D a a z y).1.mp rfl
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
    List.cons.injEq,and_true] at u
  rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  exact D.flip_pair h

theorem pair_test (g : 7≤k) (l : k≤10) (a : JointOptimal D.A k) :
    D.PricePair d e ↔ k=7+d+e ∧ frequency D.A=readout k [d,e] := by
  rw [D.pair_read_iff C T s g l a,(family_of C T s g).read_iff D a,words_iff]
  simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
  exact and_congr_left' (by omega)

end Hex.Honey.World
