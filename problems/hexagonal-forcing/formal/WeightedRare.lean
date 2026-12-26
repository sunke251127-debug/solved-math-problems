import Standard
/-! Exact control by k mod 4, for minimum area and minimum outer layer. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

noncomputable def unusual := univ.filter (fun i => ¬(D.StandardHub i ∨ D.StandardSix i))
noncomputable def positiveRegions := univ.filter (fun i => 0 < (D.figures i).D)

set_option maxHeartbeats 800000 in
theorem weight_pattern (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) :
    D.unusual.card ≤ (k-3)%4 ∧ 2*D.positiveRegions.card ≤ (k-3)%4 ∧
    D.positiveRegions.card ≤ 1 ∧
    (∀ c i, ∀ b ∈ D.ports c i, D.weight c i b ≤ 1) := by
  have a (P : D.Area → Prop) [DecidablePred P] (d : ℕ) (q : ∀ i, P i → (d:ℤ) ≤ D.gap i) :
      d*(univ.filter P).card ≤ (k-3)%4 := by
    have f (i) : (if P i then (d:ℤ) else 0) ≤ D.gap i := by
      split
      next m => exact q i m
      next => exact (D.gap_rule hk l z i).1
    have e := sum_le_sum (s:=univ) fun i _ => f i
    rw [D.gaps hk l z, ← sum_filter,sum_const,nsmul_eq_mul,mul_comm,← Nat.cast_mul] at e
    exact Int.ofNat_le.mp e
  have u : 1*D.unusual.card ≤ (k-3)%4 := by
    refine a (fun i => ¬(D.StandardHub i ∨ D.StandardSix i)) 1 ?_
    intro i n
    have e := (D.gap_rule hk l z i).1
    have m := mt (D.normal_iff hk l z i).mp n
    omega
  have v : 2*D.positiveRegions.card ≤ (k-3)%4 :=
    a (fun i => 0 < (D.figures i).D) 2 fun i m => (D.gap_rule hk l z i).2.1 m
  obtain ⟨_,s,t⟩ := D.side_totals hk l z
  have n : 2 ≤ k := by omega
  exact ⟨by omega,v,by omega,fun _ i _ m =>
    D.weight_bound (D.separated n l) l s t (D.outer_region n l z i).2.2 m⟩

theorem optimal_weights (hk : 3 ≤ k) (l : forcing D.A=k) (z : D.A.card=H k) :
    (∑ i, D.gap i)=(((k-3)%4:ℕ):ℤ) ∧ D.unusual.card ≤ (k-3)%4 ∧
    2*D.positiveRegions.card ≤ (k-3)%4 ∧ D.positiveRegions.card ≤ 1 ∧
    (∀ c i, ∀ b ∈ D.ports c i, D.weight c i b ≤ 1) := by
  subst k
  have h := D.firm (witness_iff D.A)
  have e : D.A.card=H (forcing D.A)+D.centres := by
    have u : H (forcing D.A)+D.centres ≤ D.A.card := D.outer
    omega
  exact ⟨D.gaps hk h e,D.weight_pattern hk h e⟩

end Hex.Honey.World
