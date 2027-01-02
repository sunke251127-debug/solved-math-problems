import TideRank
import Deficit

/-! The coefficients 35 and 9 separate the number of regions minus their total defect from twice the internal fee plus the boundary debit. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

variable {U : Finset D.Gate} {V : Finset D.Area}

theorem chamber_mass (hk : 3≤k) (a : Optimal D.A k) (j : D.Area) :
    2*(D.massAt j:ℤ)=35*(1-((D.figures j).D:ℤ))+
      9*(1-D.demand j+2*(D.fee j:ℤ)) := by
  obtain ⟨m,q,d⟩ := Books.labels D hk a j
  rw [massAt,demand,← D.fee_cast hk a j,← q,← d]
  simp only [Books.sizes,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with m|m|m|m|m|m|m|m|m <;>
    rw [m] <;> simp only [Books.ports,Books.defect] <;> omega

theorem volume_identity (hk : 3≤k) (a : Optimal D.A k)
    (h : i ∈ D.adjacentAreas t) (c : D.IsCut i t U V) :
    2*((D.sectionCells U V).card:ℤ)-4=
      35*((V.card:ℤ)-(∑ j ∈ V, (D.figures j).D : ℕ))+
      9*(D.debit i t+2*(∑ j ∈ V, D.fee j : ℕ)) := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  rw [D.debit_formula hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 h c,
      D.shore_rank h c,D.section_volume hk a h c]
  have b := sum_congr (s₁:=V) rfl (fun j _ => D.chamber_mass hk a j)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at b
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_ofNat]
  omega

end Hex.Honey.World
