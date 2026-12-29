import LedgerSums
import TrineBalance

/-! The two-site region with both ports shared must supply two units. For every other row, checking the degree and the parity and sign constraints on the fee suffices. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Classical
variable {D : World} {w : List ℕ} {i j : D.Area} {t u : D.Gate}
variable (P : Numbering D w)

theorem two_load (a : Optimal D.A 10) (i : D.Area)
    (x : i.val.card=1) (d : (D.joint i).card=2) : 2≤D.demand i := by
  have hk : 3≤10 := by decide
  obtain ⟨_,q,v⟩ := labels D hk a i
  rw [x] at q v
  have b : (D.figures i).q=2 := q.symm
  have z : D.split.neighbors i ⊆ D.joint i :=
    (eq_of_subset_of_card_le (show D.joint i ⊆ D.split.neighbors i from filter_subset ..)
      (by rw [d];exact b.le)).symm.subset
  have h := D.all_shared_target hk a (D.two_sites hk a b) z
  rw [World.demand,World.gap]
  omega

theorem row_test (a : Optimal D.A 10) (i : D.Area) (y : ℕ)
    (c : (y:ℤ)=D.demand i) : row i.val.card (D.joint i).card y := by
  have hk : 3≤10 := by decide
  have m := how_many D a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  have d := D.local_surplus hk a (by omega) i
  have u : (D.joint i).card≤(D.figures i).q := card_le_card (filter_subset ..)
  obtain ⟨_,q,v⟩ := labels D hk a i
  have g := D.fee_cast hk a i
  rw [row,q,v,five_iff a]
  refine ⟨by omega,u,?_,?_,?_⟩
  · intro h
    rw [if_pos h] at d
    omega
  · intro x b
    have := two_load a i x b
    omega
  rw [World.demand] at c
  omega

theorem accepts_book {L : Ledger} (a : Optimal D.A 10)
    (e : stack L=actualBook P) : accepts w L=true := by
  apply List.all_eq_true.mpr
  intro j m
  obtain ⟨i,rfl⟩ := P.full j (List.mem_range.mp m)
  apply decide_eq_true
  rw [P.cell,degree_read P a e]
  exact row_test a i _ (cost_read P a e i)

end Hex.Honey.Books
