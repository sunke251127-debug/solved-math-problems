import ChargeRoot
import TreeMinimum

/-! Arbitrarily many normal nodes and up to three distinct nodes
of gap one. This covers all four residues under the stated local bound. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


theorem no_heavy (hk : 3≤k) (a : Optimal D.A k) (e : ∀ i, D.gap i≤1) (i) :
    (D.figures i).D=0 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have v := (D.gap_rule hk l (D.clean_min a.2.2.1 a.2.2.2).2.1 i).2.1
  specialize e i
  omega

theorem charge_distinct (hk : 3≤k) (a : Optimal D.A k) (e : ∀ i, D.gap i≤1) :
    D.unusual.card=(k-3)%4 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have h (i) (_ : i ∈ univ) :
      D.fee i=if ¬(D.StandardHub i ∨ D.StandardSix i) then 1 else 0 := by
    have w := D.normal_iff hk l z i
    have := D.fee_cast hk a i
    specialize e i
    by_cases b : D.gap i=0
    · rw [if_neg (not_not.mpr (w.mp b))]
      omega
    rw [if_pos (mt w.mpr b)]
    omega
  have t := D.sum_fee hk a
  rw [sum_congr rfl h,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at t
  exact t

theorem distinct_mass (hk : 7≤k) (a : Optimal D.A k) (e : ∀ i, D.gap i≤1) :
    Attains (maxima D.A).card (2^((k-3)%4)*Charge.total ((k-3)/4))
      (∀ i, D.BestLight i) := by
  have s : 3≤k := by omega
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  by_cases q : ∃ r, D.gap r=1
  · obtain ⟨r,g⟩ := q
    have f := D.no_heavy s a e
    have b := D.binary_if_flat s a f
    have j := D.joint_exists (by rw [D.area_count_flat s a f];omega) r
    have y := D.unit_node s a (D.separated (by omega) l) g
      (fun _ => D.binary_nonneg s a b) j
    obtain ⟨d,x,h,m⟩ := D.charge_root (r:=r) s a f (fun i _ => e i)
    have w := D.root_bound y.root x h
    have v : Attains (D.value {r} d) (2^D.fee r*Charge.total ((k-3)/4)) (D.BestLight r) := by
      rw [BestLight,if_neg (show D.gap r≠0 by omega),fee,g]
      exact w
    have u := m.multiply v (by positivity)
    rw [← pow_add,add_comm _ (D.fee r),D.fee_rest s a] at u
    apply u.replace
    constructor
    · rintro ⟨z,c⟩ i
      by_cases t : i=r
      · exact t.symm ▸ c
      exact z i t
    exact fun z => ⟨fun _ _ => z _,z _⟩
  push Not at q
  have g (i) : D.gap i=0 := by
    have := D.fee_cast s a i
    specialize q i
    specialize e i
    omega
  have t := (D.optimal_weights s a.2.2.1 a.2.2.2).1
  rw [sum_eq_zero (fun i _ => g i)] at t
  have z : (k-3)%4=0 := by omega
  have k' : k=4*((k-3)/4)+3 := by omega
  have y := D.mass_regular (n:=(k-3)/4) (by omega) (by rw [← k'];exact a)
  rw [z,pow_zero,one_mul]
  have w : Attains (maxima D.A).card (Charge.total ((k-3)/4)) (D.MinimalOn univ) := y
  exact w.replace (by simp [MinimalOn,BestLight,g])

end Hex.Honey.World
