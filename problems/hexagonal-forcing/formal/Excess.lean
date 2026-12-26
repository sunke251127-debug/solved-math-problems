import ToneBound
/-! The price of surplus terminals. The argument does not use Region
switches, unbounded search, or a balancing assumption on the ports. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {b x y : D.Block} {f g : D.Block → Bool} {c : Bool} {k : ℕ}

theorem area_account :
    2*D.A.card+9+Fintype.card D.Area=9*Fintype.card D.Gate+
      (∑ i,(D.figures i).D)+2*(∑ t,D.capSum t) := by
  have a (t : D.Gate) : (D.costs t).b=(D.costs t).d+(D.costs t).r+D.capSum t :=
    (Nat.add_sub_of_le (terminal_bound (D.costs t))).symm
  have b := sum_congr (s₁:=univ) rfl fun t _ => a t
  rw [sum_add_distrib,sum_add_distrib,D.all_contacts,D.all_links] at b
  have d := sum_congr (s₁:=univ) rfl fun i _ => (D.figures i).budget_eq
  have s := D.tiles
  have h := D.total_ends
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at b d s
  omega

theorem direct_charge (a : D.Separated) (o : D.Area) :
    17*Fintype.card D.Gate+forcing D.A+4*D.centres ≤
      4*D.A.card+17+(if o ∈ D.hubs then 1 else 0) := by
  have w : D.centres ≤ (∑ i,D.innerArea i)+(∑ t,D.innerEnd t) := D.enclosed_count
  have u := sum_le_sum (s:=univ) (fun t _ => D.inner_cap t)
  have f := D.all_payments a o
  have := D.area_account
  omega

theorem all_hubs (a : D.Separated) (o : D.Area) (u : ∀ i, i ∈ D.hubs) :
    Fintype.card D.Gate=3*Fintype.card D.Area+1 ∧
    forcing D.A ≤ Fintype.card D.Area+1 ∧
    13*Fintype.card D.Area+D.centres ≤ D.A.card := by
  have q := sum_congr (s₁:=univ) rfl fun i _ => (D.atHub.mp (u i)).1
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] at q
  have d : (∑ i,(D.figures i).D)=0 := sum_eq_zero fun i _ => (D.atHub.mp (u i)).2
  have h := D.total_ends
  have p := D.all_payments a o
  rw [if_pos (u o)] at p
  have w : D.centres ≤ (∑ i,D.innerArea i)+(∑ t,D.innerEnd t) := D.enclosed_count
  have v := sum_le_sum (s:=univ) (fun t _ => D.inner_cap t)
  have g (i) : D.innerArea i=0 := by
    have f : 2*D.innerArea i ≤ (D.figures i).D := (D.bill i).2
    have := (D.atHub.mp (u i)).2
    omega
  rw [sum_eq_zero (fun i _ => g i)] at w
  have := D.area_account
  omega

theorem gates_charge (hk : 2 ≤ k) (l : Lower (OrderStates D.le) k) :
    17*Fintype.card D.Gate+k+4*D.centres ≤ 4*D.A.card+18 ∧
      (Fintype.card D.Gate < 3*k-2 →
        17*Fintype.card D.Gate+k+4*D.centres ≤ 4*D.A.card+17) := by
  obtain ⟨o⟩ := D.area_non hk l
  have a := D.separated hk l
  obtain ⟨f,p,n⟩ := D.has_best
  have m : k ≤ forcing D.A := n ▸ l f p _ ((D.law.pin_iff p _).mpr Subset.rfl)
  constructor
  · have := D.direct_charge a o
    split at this <;> omega
  intro b
  by_cases u : ∀ i, i ∈ D.hubs
  · have := D.all_hubs a o u
    omega
  obtain ⟨i,t⟩ := not_forall.mp u
  have := D.direct_charge a i
  rw [if_neg t] at this
  omega

theorem price_by_excess {d : ℕ} (hk : 2 ≤ k) (l : Lower (OrderStates D.le) k)
    (m : Fintype.card D.Gate=2*k+d) :
    H k+4*d+D.centres ≤ D.A.card ∧
    (d+2 ≤ k → H (k-d)+13*d+D.centres ≤ D.A.card) := by
  obtain ⟨a,b⟩ := D.gates_charge hk l
  constructor
  · by_cases h : 3 ≤ k
    · have := (main_result.2.2 k h).1
      omega
    have : k=2 := by omega
    rw [this,main_result.2.1]
    omega
  intro e
  by_cases v : 3 ≤ k-d
  · have := (main_result.2.2 (k-d) v).1
    omega
  rw [show k-d=2 by omega,main_result.2.1]
  omega

theorem new_lower (hk : 2 ≤ forcing D.A) :
    H (forcing D.A) + 4*(Fintype.card D.Gate-2*forcing D.A)+D.centres ≤ D.A.card := by
  have l := D.firm (witness_iff D.A)
  have t := D.gates_lower hk l
  exact (D.price_by_excess hk l (d:=Fintype.card D.Gate-2*forcing D.A)
    (Nat.add_sub_of_le t).symm).1

end Hex.Honey.World
