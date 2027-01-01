import GaugeGame

/-! After a reply, delete one observation. A pair separated by this observation loses at least one unit of total credit. -/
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
variable {A : Finset (Multiset ℕ)} {F' : Multiset ℕ → ℕ} {H : ℕ → Multiset ℕ}

def Margin (A : Finset (Multiset ℕ)) (P : Finset ℕ) (q : ℕ → ℕ)
    (c : Multiset ℕ → ℕ) :=
  ∀ T ∈ A, ∀ U ∈ A, T≠U → 0<c T → 0<c U →
    c T+c U≤(differing P (signal q T) (signal q U)).card+1

theorem Margin.finish (h : Margin A ∅ q F') : Alone A F' := by
  intro T t U u l s
  by_contra n
  have w := h T t U u n l s
  simp only [differing,filter_empty,card_empty] at w
  omega

theorem Margin.next (h : Margin A P q F') (a : i ∈ P) (v : ℕ) :
    Margin A (P.erase i) q (vote F' (q i) v) := by
  intro T t U u d l s
  have x := vote_upper F' (q i) v T
  have y := vote_upper F' (q i) v U
  have w := h T t U u d (l.trans_le x) (s.trans_le y)
  have m : differing (P.erase i) (signal q T) (signal q U)=
      (differing P (signal q T) (signal q U)).erase i := by
    ext j
    simp only [differing,mem_filter,mem_erase,and_assoc]
  rw [m]
  by_cases e : query (q i) T=query (q i) U
  · have r : i ∉ differing P (signal q T) (signal q U) := fun h => (mem_filter.mp h).2 e
    rw [erase_eq_of_notMem r]
    omega
  have f : i ∈ differing P (signal q T) (signal q U) := mem_filter.mpr ⟨a,e⟩
  rw [card_erase_of_mem f]
  simp only [vote] at l s ⊢
  split_ifs at l s ⊢ <;> omega

theorem Margin.win (h : Margin A P q F') (z : P.card+r≤b) :
    Search A b F' r := by
  induction b generalizing P F' r with
  | zero =>
    have a : P=∅ := card_eq_zero.mp (by omega)
    subst P
    exact h.finish
  | succ b ih =>
    rcases P.eq_empty_or_nonempty with f|⟨i,u⟩
    · subst P
      exact one_search h.finish _ _
    refine .inr ⟨q i,fun l => ih h (by omega),fun v => ih (h.next u v) ?_⟩
    have t := card_pos.mpr (show P.Nonempty from ⟨i,u⟩)
    rw [card_erase_of_mem u]
    omega

theorem Protect.margin (h : Protect n x y z P q 0 e) :
    Margin (packets n x y z) P q (fun _ => e+1) := by
  intro T t U u d _ _
  by_contra! w
  obtain ⟨E,W,a,b,c⟩ := (ambiguity (S:=P) (r:=0) (s:=e)
    (signal q T) (signal q U)).mpr (by omega)
  exact d (h T t U u E W a b c)

end Forests
end Hex.Honey
