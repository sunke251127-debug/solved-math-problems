import TreeRestrict
import TreeRounds

namespace Screening.TreeTests
open Finset
open scoped Classical
variable {ι : Type} [DecidableEq ι]

def patch (F : Finset ι) (s : ι → Bool) (f : F → Bool) :=
  fun j => if e : j ∈ F then f ⟨j,e⟩ else s j

noncomputable def box (F : Finset ι) (s : ι → Bool) : Finset (ι → Bool) :=
  univ.image (patch F s)

theorem box_size (F : Finset ι) (s : ι → Bool) : (box F s).card = 2^F.card := by
  have p : Function.Injective (patch F s) := by
    intro f g e
    funext j
    simpa [patch,j.property] using congrFun e j.val
  rw [box,card_image_of_injective _ p,card_univ,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_coe]

theorem box_fits {F : Finset ι} {s x : ι → Bool} (h : x ∈ box F s) : fits F s x := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp h
  intro j hj
  simp [patch,hj]

theorem box_member (F : Finset ι) (s : ι → Bool) : s ∈ box F s := by
  refine mem_image.mpr ⟨fun i => s i.val, mem_univ _,?_⟩
  funext i
  simp [patch]

variable [Fintype ι] {w q : ℕ} {A : Finset (Test ι)}
  {B : (A → Bool) → Finset (Test ι)}

theorem batch_lower (p : two A B (2*Fintype.card ι+2+w) q) :
    Fintype.card ι+2^(Fintype.card ι-w-A.card) ≤ q := by
  by_cases g : A.card+w ≤ Fintype.card ι
  · obtain ⟨F,s,k,h⟩ := keep_cube A p.1 g
    let ans := word A (s,false)
    have j (z t : State ι) (f : z.1 ∈ box F s) (u : t.1 ∈ box F s) :
        agrees A z t := fun D hd => h D hd z t (box_fits f) (box_fits u)
    have a : knows (B ans) (box F s) := by
      intro z t hz ht v
      have e : word A z=ans := word_iff.mpr (j z _ hz (box_member F s))
      exact p.2.2 z t (j z t hz ht) (by rw [e]; exact v)
    have l := relative_lower a (box_size F s) (by omega) (p.2.1 ans).1
    have b := (p.2.1 ans).2
    rw [show Fintype.card ι-w-A.card=F.card-w by omega]
    omega
  rw [show Fintype.card ι-w-A.card=0 by omega, Nat.pow_zero]
  exact two_lower p

end Screening.TreeTests
