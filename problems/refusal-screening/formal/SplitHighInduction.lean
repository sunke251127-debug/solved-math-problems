import SplitHighStart
import SplitHighSum

/-! Induction at fixed weight cap, conditional only on two explicit
arithmetic statements with no set or graph parameters. -/
namespace Screening.Split.High
open Finset Screening.Hits Screening.Pairs
open Screening.Plane hiding first
open Screening.Split.Ordering
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a b u v j : α}
variable {E : Fam α} {C : Finset α → Finset α} {e f : Finset α} {o : α → ℕ}
variable {t s c h d l : ℕ} {m : Finset α → ℕ}


variable [Fintype α]

theorem equality (q : Candidate E T m t c) (p : Panel E T C (t+c-1))
    (b : ∀ e ∈ E, Paid E C t c m e) : (supp E).card ≤ t+1 := by
  have n : ∀ e ∈ E, loadEdge E m e ≤ (peak t c:ℚ)*credit E C e :=
    fun e em => (b e em).1
  have z := sum_le_sum n
  have u := z
  rw [sum_load q.graph.shape,← mul_sum] at u
  have g := mul_le_mul_of_nonneg_left (budget p.cover p.tests)
    (show (0:ℚ) ≤ peak t c by positivity)
  rw [mul_one] at g
  have a : total E m ≤ peak t c := by exact_mod_cast u.trans g
  apply size_of_uniform q a
  have eq : (∑ e ∈ E, loadEdge E m e) =
      ∑ e ∈ E, (peak t c:ℚ)*credit E C e := by
    refine le_antisymm z ?_
    rw [sum_load q.graph.shape,← mul_sum]
    exact g.trans (by exact_mod_cast q.top)
  exact fun e em => (b e em).2 (((sum_eq_sum_iff_of_le n).mp eq e em).ge)

theorem inductive_step (two : DualTest) (one : LeafTest)
    (ht : 4 ≤ t) (hc : 2 ≤ c) (high : 2*c ≤ t+1)
    (ih : Bound α (t-1) c) : Bound α t c := by
  intro E T m h
  rcases lt_or_ge (total E m) (peak t c) with u|u
  · exact ⟨u.le,fun r => (u.not_ge r).elim⟩
  apply small_graph h (by omega)
  rcases le_total (supp E).card (t+1) with r|r
  · exact r
  have q : Candidate E T m t c := ⟨h,ht,hc,high,ih,u⟩
  obtain ⟨C,p,g⟩ := padded q r
  apply equality q p
  intro e em
  obtain ⟨w,f,mw⟩ := g e em
  obtain ⟨a,v,_,rfl⟩ := card_eq_two.mp (h.graph.shape e em).1
  rcases le_total (deg E a) (deg E v) with d|d
  · exact edge_check two one q p em d f mw
  · rw [pair_comm] at em f mw ⊢
    exact edge_check two one q p em d f mw

theorem by_induction (two : DualTest) (one : LeafTest)
    (ht : 3 ≤ t) (hc : 2 ≤ c) (high : 2*c ≤ t+2) : Bound α t c := by
  induction t with
  | zero => omega
  | succ n ih =>
    by_cases base : n+1=3 ∨ n+1=2*c-2
    · exact initial ht hc base (by omega)
    exact inductive_step two one (by omega) hc (by omega) (ih (by omega) (by omega))

end Screening.Split.High
