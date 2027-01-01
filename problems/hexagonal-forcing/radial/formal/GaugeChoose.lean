import GaugeBalance

/-! Given disjoint sets of observation labels assigned to the prescribed panels, compute their masses and certify recovery. -/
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
theorem picked_menu (p : Shores.Five.Valid x y z) (s : n=total x y z)
    (B : ℕ → Finset ℕ) (w : ∀ i ∈ indices x z, ∀ m ∈ B i, q m ∈ panel n i) :
    ((indices x z).biUnion B).card=(∑ i ∈ indices x z, (B i).card) ∧
    (∀ i ∈ indices x z, mass ((indices x z).biUnion B) q n i=(B i).card) := by
  constructor
  · apply card_biUnion
    intro i u j v d
    exact disjoint_left.mpr fun m h t =>
      disjoint_left.mp (panel_split p s u v d) (w i u m h) (w j v m t)
  intro i u
  apply congrArg Finset.card
  ext m
  constructor
  · intro l
    obtain ⟨g,h⟩ := mem_filter.mp l
    obtain ⟨j,v,t⟩ := mem_biUnion.mp g
    have d : i=j := by
      by_contra a
      exact disjoint_left.mp (panel_split p s u v a) h (w j v m t)
    rwa [d]
  intro h
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,u,h⟩,w i u m h⟩

theorem menu (p : Shores.Five.Valid x y z) (s : n=total x y z)
    (B : ℕ → Finset ℕ) (w : ∀ i ∈ indices x z, ∀ m ∈ B i, q m ∈ panel n i)
    (h : ∀ i ∈ indices x z, (B i).card=f i)
    (u : Coverage (indices x z) f (r+2*e+1)) :
    ∃ P : Finset ℕ, Protect n x y z P q r e ∧ P.card=∑ i ∈ indices x z, f i := by
  obtain ⟨l,v⟩ := picked_menu p s B w
  refine ⟨_,(gauge_test p s).mpr ?_,l.trans (sum_congr rfl h)⟩
  intro i a j b d
  rw [v i a,v j b,h i a,h j b]
  exact u i a j b d

theorem one_copy (p : Shores.Five.Valid x y z) (s : n=total x y z)
    (c : ∀ i ∈ indices x z, f i≤4)
    (u : Coverage (indices x z) f (r+2*e+1)) :
    ∃ P : Finset ℕ, Protect n x y z P id r e ∧ P.card=∑ i ∈ indices x z, f i := by
  choose B w h using fun i => portion (f i) (panel n i)
  refine menu p s B (fun i _ _ l => w i l) ?_ u
  intro i a
  obtain ⟨l,v⟩ := valid_index p s a
  rw [h,panel_count l v,min_eq_left (c i a)]

end Forests
end Hex.Honey
