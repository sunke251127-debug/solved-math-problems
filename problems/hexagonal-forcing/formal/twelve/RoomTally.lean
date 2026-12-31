import SmallRooms

/-! Conservation of terminals. The number of private rooms equals a linear term adjusted by total defect and the number of ternary rooms. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem end_tally (hk : 3≤k) (a : Optimal D.A k) :
    (D.forks 1).card+(D.forks 2).card+(D.forks 3).card=2*k ∧
    (D.forks 1).card + 2*((k-3)/4) + (∑ i,(D.figures i).D)=2*k+(D.forks 3).card ∧
    (∑ i,(D.figures i).D) ≤ 2 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  letI := D.area_non (by omega) l
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  let f := fun r t => if D.numRegion t=r then 1 else (0:ℕ)
  have id (r) : (∑ t, f r t)=(D.forks r).card := by simp [f,forks]
  have u (t : D.Gate) (_ : t ∈ univ) : f 1 t+f 2 t+f 3 t=1 := by
    have := D.area_pos t
    have := (D.six_cells hk a.2.2.1 a.2.2.2 t).1
    rcases (show D.numRegion t=1 ∨ D.numRegion t=2 ∨ D.numRegion t=3 by omega) with h|h|h <;>
      simp [f,h]
  have c := sum_congr rfl u
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_univ,id] at c
  rw [(D.side_totals hk l z).1] at c
  obtain ⟨_,d,_,r⟩ := D.profile_ledger hk l z
  have := D.count_areas hk l z
  have := (D.fork_count hk l z).1
  have u : D.qty 2+D.qty 4=0 ∨ D.qty 5+D.qty 7=0 := by omega
  exact ⟨c,by omega,by rcases u with u|u <;> omega⟩

theorem many_private (hk : 3≤k) (a : Optimal D.A k) :
    2*k+(D.forks 3).card ≤ (D.forks 1).card + 2*((k-3)/4) + 2 ∧ (D.forks 1).Nonempty := by
  obtain ⟨_,b,c⟩ := D.end_tally hk a
  exact ⟨by omega,card_pos.mp (by omega)⟩

end Hex.Honey.World
