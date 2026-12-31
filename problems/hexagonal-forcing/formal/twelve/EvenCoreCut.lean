import CutRim

/-! Exact half-size cuts are allowed. A support off the contracted set would force at least two cells in the overlapping fibre. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Pendants
variable {K S T U V X Y R : Finset Pt} {p q r x y z : Pt} {c : Bool} {F : Chart c}
variable {w : Pt → ℕ} {H : ℕ → Prop} {π : Pt → Pt} {L : Pt → Finset Pt}

theorem Spread.anchor_pair (a : Spread A K π w) (g : Pendant A U p)
    (i : x ∈ U) (j : x ∈ K) (small : ∀ y ∈ K, U.card+w y≤A.card+1) : p ∈ K := by
  by_contra m
  have f := g.enter a.linked a.sub j i m
  have t := a.onto _ g.outside
  have r : A ⊆ U ∪ fibre A π (π p) := by
    intro y n
    by_cases u : π p=π y
    · exact mem_union_right _ (in_fibre.mpr ⟨n,u.symm⟩)
    have l := a.onto y n
    exact mem_union_left _ (g.enter (a.connected _ l) (filter_subset _ _) (a.own l) (f l)
      (fun b => u (in_fibre.mp b).2) (in_fibre.mpr ⟨n,rfl⟩))
  have pin {z : Pt} (e : z∈U) (v : Adj p z) : z∈U ∩ fibre A π (π p) := by
    refine mem_inter.mpr ⟨e,in_fibre.mpr ⟨g.sub e,?_⟩⟩
    exact (by_contra (fun h => m (a.separate _ g.outside _ (g.sub e) v h))).symm
  obtain ⟨u,v,b,d,ne,du,db,_⟩ := g.mouth
  have l := card_union_add_card_inter U (fibre A π (π p))
  have s := card_le_card r
  have o := small _ t
  rw [a.weight _ t] at l
  exact ne (card_le_one.mp (by omega : (U ∩ fibre A π (π p)).card≤1) _ (pin v du) _ (pin d db))

def Balanced (H : ℕ → Prop) (A K R : Finset Pt) (L : Pt → Finset Pt) (w : Pt → ℕ) :=
  Bundle A K R L w ∧ SafeCore H K w ∧ (∀ m, H m → 2*m≤A.card) ∧ ∀ p ∈ R, H (L p).card

theorem Balanced.budget (a : Balanced H A K R L w) (r : H U.card) :
    ∀ y ∈ K, U.card+w y≤A.card+1 := by
  intro y m
  have h := a.2.2.1 _ r
  by_cases j : y∈R
  · have s := a.2.2.1 _ (a.2.2.2 y j)
    have p := a.1.mass y j
    omega
  have := a.1.zero y m j
  omega

theorem Balanced.avoid (a : Balanced H A K R L w) (g : Pendant A U p)
    (r : H U.card) : Disjoint U K := by
  apply disjoint_left.mpr
  intro x i j
  have f := a.1.fold
  have m := f.anchor_pair g i j (a.budget r)
  exact a.2.1 _ _ (f.project g m i j) ((f.volume g m i j) ▸ r)

theorem Balanced.recover (a : Balanced H A K R L w) : stem H A=K := by
  refine Subset.antisymm ?_ ?_
  · intro x i
    obtain ⟨j,n⟩ := mem_filter.mp i
    by_contra t
    obtain ⟨p,m,b⟩ := a.1.cover x j t
    exact n ⟨_,p,a.1.leg p m,a.2.2.2 p m,b⟩
  intro x i
  refine mem_filter.mpr ⟨a.1.sub i,?_⟩
  rintro ⟨U,p,g,r,h⟩
  exact disjoint_left.mp (a.avoid g r) h i

end Pendants

end Hex.Honey
