import CutOrder
import CutProjection

/-! Recovery of a contracted core solely from the unmarked set of cells. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Pendants
variable {A B K S T U V X Y : Finset Pt} {p q r x y z : Pt} {c : Bool} {F : Chart c}
variable {w : Pt → ℕ} {H : ℕ → Prop} {π : Pt → Pt}


def SafeCore (H : ℕ → Prop) (K : Finset Pt) (w : Pt → ℕ) : Prop :=
  ∀ S p, Pendant K S p → ¬ H (∑ y ∈ S, w y)

structure Recognized (H : ℕ → Prop) (A K : Finset Pt) (π : Pt → Pt)
    (w : Pt → ℕ) : Prop extends Spread A K π w where
  safe : SafeCore H K w
  small : ∀ m, H m → ∀ y ∈ K, m+w y<A.card
  cover : ∀ x ∈ A, x ∉ K → ∃ U p, Pendant A U p ∧ H U.card ∧ x ∈ U

theorem Recognized.avoid (a : Recognized H A K π w) (g : Pendant A U p)
    (r : H U.card) : Disjoint U K := by
  apply disjoint_left.mpr
  intro x i j
  have f := a.toSpread
  have m := f.anchor g i j (a.small _ r)
  exact a.safe _ _ (f.project g m i j) ((f.volume g m i j) ▸ r)

theorem Recognized.recover (a : Recognized H A K π w) : stem H A=K := by
  refine Subset.antisymm ?_ ?_
  · intro x i
    obtain ⟨j,n⟩ := mem_filter.mp i
    by_contra t
    exact n (a.cover x j t)
  intro x i
  refine mem_filter.mpr ⟨a.sub i,?_⟩
  rintro ⟨U,p,g,r,h⟩
  exact disjoint_left.mp (a.avoid g r) h i

theorem Recognized.rigid {τ : Pt → Pt} {f : Pt → ℕ}
    (a : Recognized H A K π w) (b : Recognized H B S τ f)
    (e : B=A.image F.f) : S=K.image F.f := by
  rw [← a.recover,← b.recover,e,stem_map]

def Sizes12 (n : ℕ) := n=24 ∨ n=37 ∨ n=46

theorem short12 (s : A.card=101) (f : ∀ y ∈ K, w y ≤ 47) :
    ∀ m, Sizes12 m → ∀ y ∈ K, m+w y < A.card := by
  intro m r y h
  have := f y h
  unfold Sizes12 at r
  omega

end Pendants
end Hex.Honey
