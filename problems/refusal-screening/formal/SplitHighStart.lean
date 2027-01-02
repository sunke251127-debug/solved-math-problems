import SplitHighGraph
import SplitMiddle

/-! The two induction bases use the prescribed-cover theorem at the
transition and at t = 3. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


theorem initial [Fintype α] (ht : 3 ≤ t) (hc : 2 ≤ c)
    (eq : t=3 ∨ t=2*c-2) (b : 2*c-2 ≤ t) : Bound α t c := by
  intro E T m h
  rcases le_total (supp E).card (t+1) with q|q
  · exact small_graph h (by omega) q
  obtain ⟨R,sub,s,g⟩ := extend_cover h (by omega)
  have a := card_sdiff_add_card_eq_card sub
  have w : total E m = Score E R m := by unfold total Score;omega
  rw [show t+c-1=R.card+(c-1) by omega] at g
  obtain ⟨le,full⟩ := Direct.rigid (T:=R) (s:=c-1) ht (by omega) (by omega) s g
  rw [show target R.card (c-1)=peak t c by
    rw [s,boundary (by omega),Nat.sub_add_cancel (show 1 ≤ c by omega)];rfl] at le full
  rw [w]
  refine ⟨le,fun ge => ?_⟩
  obtain ⟨_,z,sz,all⟩ := full (le_antisymm le ge)
  rw [show best R.card (c-1)=1 by unfold best;omega] at sz all
  refine ⟨by omega,?_,fun e m => (all e m).trans (by omega)⟩
  intro e u en
  have o : ∃ x ∈ e, x ∈ R := by
    by_contra! bad
    have sub' : e ⊆ supp E \ R := fun x xm => mem_sdiff.mpr ⟨u xm,bad x xm⟩
    have := card_le_card sub'
    omega
  exact z.symm ▸ mem_eligible.mpr ⟨u,en,o⟩

end Screening.Split.High
