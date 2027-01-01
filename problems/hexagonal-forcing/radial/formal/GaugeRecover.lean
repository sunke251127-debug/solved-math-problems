import GaugeGap

/-! Necessary and sufficient condition for a design, allowing repeated positions and independent errors. -/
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

def Coverage (J : Finset ℕ) (w : ℕ → ℕ) (d : ℕ) :=
  ∀ i ∈ J, ∀ j ∈ J, i≠j → d≤w i+w j

def Protect (n x y z : ℕ) (P : Finset ℕ) (q : ℕ → ℕ) (r e : ℕ) :=
  ∀ T ∈ packets n x y z, ∀ U ∈ packets n x y z,
    ∀ E word, (E : Finset ℕ).card≤r → PossibleWord P (signal q T) E word e →
      PossibleWord P (signal q U) E word e → T=U

theorem gauge_test (p : Shores.Five.Valid x y z) (s : n=total x y z) :
    Protect n x y z P q r e ↔ Coverage (indices x z) (mass P q n) (r+2*e+1) := by
  constructor
  · intro a i u j v h
    rw [← sharp_pair p s u v h]
    by_contra! m
    obtain ⟨E,W,c,b,d⟩ := (ambiguity (S:=P) (r:=r) (s:=e)
      (signal q (caseTable n x y z i)) (signal q (caseTable n x y z j))).mpr (by omega)
    exact h (omitted_inj p s u v (a _ (omitted p s (mem_Ico.mp u).1 (mem_Ico.mp u).2)
      _ (omitted p s (mem_Ico.mp v).1 (mem_Ico.mp v).2) _ _ c b d))
  intro a T l U g E W b c d
  by_contra f
  obtain ⟨i,u,j,v,h,t⟩ := panel_pair p s l g f
  have m := (ambiguity (r:=r) (signal q T) (signal q U)).mp ⟨E,W,b,c,d⟩
  have o : picks P q n i ∪ picks P q n j ⊆ differing P (signal q T) (signal q U) := by
    intro y k
    rcases mem_union.mp k with k|k
    · exact mem_filter.mpr ⟨(mem_filter.mp k).1,t _ (.inl (mem_filter.mp k).2)⟩
    exact mem_filter.mpr ⟨(mem_filter.mp k).1,t _ (.inr (mem_filter.mp k).2)⟩
  have w := card_le_card o
  rw [card_union_of_disjoint (cheap_pair p s u v h P q)] at w
  have z := a i u j v h
  unfold mass at z
  omega

end Forests
end Hex.Honey
