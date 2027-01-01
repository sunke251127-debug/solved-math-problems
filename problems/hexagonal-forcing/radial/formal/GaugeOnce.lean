import GaugeChoose

/-! Sharp budget and full characterization for unrepeated queries, in the original cell positions. -/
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
theorem one_limit (p : Shores.Five.Valid x y z) (s : n=total x y z)
    (P : Finset ℕ) (u : i ∈ indices x z) : mass P id n i≤4 := by
  obtain ⟨l,r⟩ := valid_index p s u
  rw [← panel_count l r]
  exact card_le_card fun _ v => (mem_filter.mp v).2

theorem without_repeats (p : Shores.Five.Valid x y z) (s : n=total x y z) :
    (∃ P : Finset ℕ, Protect n x y z P id r e ∧ P.card≤b) ↔
    r+2*e+1≤8 ∧ price (x+z-1) (r+2*e+1)≤b := by
  obtain ⟨i,u,j,v,d⟩ := one_lt_card.mp (enough p)
  constructor
  · rintro ⟨P,a,c⟩
    have h := (gauge_test p s).mp a i u j v d
    have := one_limit p s P u
    have := one_limit p s P v
    exact ⟨by omega,(protect_cost p s a).trans c⟩
  rintro ⟨l,w⟩
  have t (j) (_ : j ∈ indices x z) : schedule (r+2*e+1) i j≤4 :=
    (schedule_le ..).trans (by unfold upperHalf;omega)
  obtain ⟨P,h,c⟩ := one_copy (r:=r) (e:=e) p s t (schedule_works _ _ _)
  rw [schedule_cost (enough p) u,indices_card] at c
  exact ⟨P,h,c.le.trans w⟩

theorem optimal_weights (p : Shores.Five.Valid x y z) (s : n=total x y z)
    (b : 3≤x+z-1) (c : P.card=price (x+z-1) (r+2*e+1)) :
    Protect n x y z P q r e ↔
      ∃ i ∈ indices x z, ∀ j ∈ indices x z, mass P q n j=schedule (r+2*e+1) i j := by
  rw [gauge_test p s]
  constructor
  · intro a
    rw [← indices_card] at b c
    exact balanced a b (le_antisymm ((paid p s P q).trans c.le) (minimum_weight a (enough p)))
  rintro ⟨i,_,f⟩ j u k v h
  rw [f j u,f k v]
  exact schedule_works (indices x z) _ _ j u k v h

theorem least_order (p : Shores.Five.Valid x y z) (s : n=total x y z) (l : x+z-1=2) :
    Protect n x y z P q r e ↔ r+2*e+1≤mass P q n 1+mass P q n 2 := by
  rw [gauge_test p s]
  constructor
  · intro a
    exact a 1 (mem_Ico.mpr (by omega)) 2 (mem_Ico.mpr (by omega)) (by decide)
  intro h i a j b t
  have w := mem_Ico.mp a
  have v := mem_Ico.mp b
  rcases (show i=1 ∧ j=2 ∨ i=2 ∧ j=1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem clean_budget (p : Shores.Five.Valid x y z) (s : n=total x y z) :
    (∃ P : Finset ℕ, Protect n x y z P id 0 0 ∧ P.card≤b) ↔ x+z-2≤b := by
  rw [without_repeats p s]
  have r := enough p
  rw [indices_card] at r
  simp only [price,upperHalf]
  omega

end Forests
end Hex.Honey
