import TideMass
import TrineMinus
import TrineCore

/-! The residue 8(m−2) modulo 35 is an actual small integer. A debit of two forces a positive fee on the excluded region. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

variable {U : Finset D.Gate} {V : Finset D.Area}

def stamp (m : ℕ) := (8*(m-2))%35

theorem debit_fee (hk : 3≤k) (a : Optimal D.A k)
    (h : i ∈ D.adjacentAreas t) :
    0≤D.debit i t ∧ D.debit i t≤2 ∧ D.debit i t≤2*(D.fee i:ℤ)+1 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  obtain ⟨_,n,m,_⟩ := D.edge_weight hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 h
  unfold debit
  by_cases b : D.valence i t<0
  · have e := D.loss_iff.mpr ⟨h,b⟩
    obtain ⟨r,p,_⟩ := D.ternary_root hk a (D.loss_arity hk a e).1
    have := (D.loss_hub trine_tables hk a p e).2.2.1
    omega
  omega

theorem stamp_identity (hk : 3≤k) (a : Optimal D.A k)
    (h : i ∈ D.adjacentAreas t) (c : D.IsCut i t U V) :
    (stamp (D.sectionCells U V).card:ℤ)=D.debit i t+2*((∑ j ∈ V, D.fee j : ℕ):ℤ) ∧
    stamp (D.sectionCells U V).card≤2*((k-3)%4)+1 := by
  have l : D.fee i+(∑ j ∈ V, D.fee j)≤(k-3)%4 := by
    rw [← D.sum_fee hk a,← sum_insert c.2.1]
    exact sum_le_sum_of_subset (subset_univ _)
  obtain ⟨d,_,g⟩ := D.debit_fee hk a h
  have s := D.volume_identity hk a h c
  have b : 2≤(D.sectionCells U V).card := by rw [D.section_volume hk a h c]; omega
  let X : ℤ := D.debit i t+2*((∑ j ∈ V, D.fee j : ℕ):ℤ)
  let Y : ℤ := (V.card:ℤ)-(∑ j ∈ V,(D.figures j).D : ℕ)
  have w : 0≤X ∧ X≤2*((k-3)%4:ℕ)+1 ∧ X<35 := by unfold X; omega
  have y : (((8*((D.sectionCells U V).card-2):ℕ):ℤ))=X+(4*Y+X)*35 := by
    unfold X Y
    omega
  have e : (stamp (D.sectionCells U V).card:ℤ)=X := by
    rw [stamp,Int.natCast_emod,y,Nat.cast_ofNat,Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt w.1 w.2.2
  exact ⟨e,by omega⟩

theorem stamp_zero (hk : 3≤k) (a : Optimal D.A k)
    (h : i ∈ D.adjacentAreas t) (c : D.IsCut i t U V) :
    stamp (D.sectionCells U V).card%2=1 ↔ D.valence i t=0 := by
  have z := (D.stamp_identity hk a h c).1
  have s := D.debit_fee hk a h
  unfold debit at z s
  omega

end Hex.Honey.World
