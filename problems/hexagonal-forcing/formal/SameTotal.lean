import RegionRows

/-! Bins partition the maxima. Allow different ambient dimensions
on the two sides. -/
namespace Hex.Honey
open Finset
open scoped Classical
variable {A B : Finset Pt}

theorem World.frequency_sum (D : World) (n : ℕ) (w : Fintype.card D.Block ≤ n) :
    (maxima D.A).card=∑ j ∈ range (n+1), frequency D.A j := by
  have u : maxima D.A=(range (n+1)).biUnion (bin D.A) := by
    ext X
    rw [in_maxima,mem_biUnion]
    constructor
    · intro m
      obtain ⟨f,y,rfl⟩ := D.coding.decode m
      exact ⟨_,mem_range.mpr (Nat.lt_succ_of_le ((card_le_univ (pins D.le f)).trans w)),
        in_bin.mpr ⟨m,D.coding.price y⟩⟩
    rintro ⟨_,_,z⟩
    exact (in_bin.mp z).1
  rw [u,card_biUnion]
  · rfl
  intro i _ j _ a
  rw [Function.onFun,disjoint_left]
  intro X c v
  obtain ⟨g,t⟩ := in_bin.mp c
  obtain ⟨f,y,rfl⟩ := D.coding.decode g
  exact a (((D.coding.price_iff y i).mp t).symm.trans
    ((D.coding.price_iff y j).mp (in_bin.mp v).2))

theorem match_mass (D E : World) (v : ∀ j, frequency D.A j=frequency E.A j) :
    (maxima D.A).card=(maxima E.A).card := by
  let n := max (Fintype.card D.Block) (Fintype.card E.Block)
  rw [D.frequency_sum n (le_max_left ..),E.frequency_sum n (le_max_right ..)]
  exact sum_congr rfl fun _ _ => v _

end Hex.Honey
