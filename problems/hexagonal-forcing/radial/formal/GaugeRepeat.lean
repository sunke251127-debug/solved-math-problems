import GaugeChoose

/-! Labels for repeated observations. There is no upper bound on the multiplicity assigned to one panel. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
open Radial
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)}
  {h i j x y z u v w k n : ℕ} {D E : World}
variable {R S U V : Multiset ℕ} {K : Rows} {a b c d e m : ℕ}
open Channel
variable {P J L : Finset ℕ} {q : ℕ → ℕ} {r t : ℕ}
variable {f g : ℕ → ℕ}
def repeatBin (m : ℕ) := 2+times (Nat.unpair m).1

theorem copies (p : Shores.Five.Valid x y z) (s : n=total x y z)
    (u : Coverage (indices x z) f (r+2*e+1)) :
    ∃ P : Finset ℕ, Protect n x y z P repeatBin r e ∧ P.card=∑ i ∈ indices x z, f i := by
  let B := fun i => (range (f i)).image (Nat.pair i)
  refine menu p s B ?_ ?_ u
  · intro i _ m g
    obtain ⟨j,_,rfl⟩ := mem_image.mp g
    simp [repeatBin,Nat.unpair_pair,panel]
  intro i _
  have v : Function.Injective (Nat.pair i) := by
    intro a b h
    have t := congrArg Nat.unpair h
    simpa using t
  exact (card_image_of_injective _ v).trans (card_range _)

end Forests
end Hex.Honey
