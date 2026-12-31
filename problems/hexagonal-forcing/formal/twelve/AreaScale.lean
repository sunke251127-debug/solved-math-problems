import BranchComplete16

/-! Cell counts recover valence. This gives an exact recognition budget for the seven ordinary cell components at order sixteen. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

variable {n : ℕ}

theorem bare_size (p : 0<n) (a : Optimal D.A (4*n+4)) (i : D.Area) :
    2*i.val.card + 10=5*(D.figures i).q := by
  have hk : 3≤4*n+4 := by omega
  have l : Lower (OrderStates D.le) (4*n+4) := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have f := D.no_defects hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 (by omega) i
  have h := D.optimal_compact hk a i
  obtain ⟨m,_,w⟩ := (D.sector i).neutral h f
  have j := (D.sector i).contact_total h.small
  have v := (D.sector i).bare_card h
  have z : i.val.card=(D.sector i).x+(D.sector i).y+(D.sector i).z := (D.sector i).area
  change _ = 5*(D.sector i).qnum
  omega

theorem rest_size (p : 0<n) (a : Optimal D.A (4*n+4)) :
    D.rest.card=15*n+15 := by
  have hk : 3≤4*n+4 := by omega
  have l : Lower (OrderStates D.le) (4*n+4) := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.side_totals hk l (D.clean_min a.2.2.1 a.2.2.2).2.1).1
  obtain ⟨r,g,_⟩ := D.unique_gap (n:=n) a
  have y := (D.one_root p a g).2.1
  have f : D.rest.card=∑ i : D.Area, i.val.card :=
    (congrArg Finset.card (regions_all D.rest)).symm.trans ((regions D.rest).card univ)
  have x := sum_congr (show (univ : Finset D.Area)=univ from rfl) (fun i _ => D.bare_size p a i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_univ,smul_eq_mul] at x
  have v := D.total_ends
  omega

theorem twelve_hits (a : Optimal D.A 16) : (∑ i,(D.joint i).card)≤12 := by
  obtain ⟨r,g,_⟩ := D.unique_gap (n:=3) a
  haveI : Nonempty D.Area := ⟨r⟩
  have x := (D.one_root (n:=3) (by decide) a g).2.1
  have v := D.excess_all
  have q := D.tie_degree univ
  simp only [D.ties_all] at q
  omega

end Hex.Honey.World
