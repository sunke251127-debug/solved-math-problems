import JoinPanel

/-! Unconditional lower bound. The only inputs are a finite edge-connected
set of unit cells with Euler characteristic 1, a perfect matching and the
forcing threshold defined directly by maximum independent vertex sets. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ}

theorem explicit_area [Nonempty D.Area] (s : D.Separated) (h : 4 < Fintype.card D.Gate) :
    (D.certificate s h).area = D.A.card := D.tiles

theorem at_least (hk : 3 ≤ k) (lo : Lower (OrderStates D.le) k) :
    sizeFormula k ≤ D.A.card := by
  have n : 2 ≤ k := by omega
  letI := D.area_non n lo
  have g := D.gates_lower n lo
  have s := D.separated n lo
  have h : 4 < Fintype.card D.Gate := by omega
  rw [← D.explicit_area s h]
  exact (D.certificate s h).lower hk lo

theorem raw_bound (lo : Lower (OrderStates D.le) k) : sizeFormula k ≤ D.A.card := by
  by_cases h : 3 ≤ k
  · exact D.at_least h lo
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · exact Nat.zero_le _
  · exact card_pos.mpr D.flat.non
  · exact D.lower_two lo

theorem positive (h : ∀ n, Witness D.patch.C n ↔ k ≤ n) : 1 ≤ k := by
  by_contra! n
  obtain ⟨f,_,S,u,b⟩ := (D.pin_transfer 0).mp ((h 0).mpr (by omega))
  have z := card_eq_zero.mp (Nat.eq_zero_of_le_zero b)
  have eq (t : Bool) : (fun _ => t)=f := u _ (fun _ _ _ => id) (by simp [Agrees,z])
  exact Bool.false_ne_true (congrFun ((eq false).trans (eq true).symm) D.anyBlock)

theorem lower (h : ∀ n, Witness D.patch.C n ↔ k ≤ n) :
    1 ≤ k ∧ sizeFormula k ≤ D.A.card :=
  ⟨D.positive h,D.raw_bound (D.firm h)⟩

theorem stability (hk : 3 ≤ k) (lo : Lower (OrderStates D.le) k) :
    2*k ≤ Fintype.card D.Gate ∧
    70*k + 31*(Fintype.card D.Gate-2*k) +
      8*(∑ t : D.Gate, ((D.room t.val).card - (D.numContact t + D.numRegion t))) ≤
    8*D.A.card+34 := by
  have n : 2 ≤ k := by omega
  letI := D.area_non n lo
  have g := D.gates_lower n lo
  have s := D.separated n lo
  have h : 4 < Fintype.card D.Gate := by omega
  have v := (D.certificate s h).strong lo
  rw [D.explicit_area] at v
  exact v

theorem tight (hk : 3 ≤ k) (lo : Lower (OrderStates D.le) k) (eq : D.A.card=sizeFormula k) :
    (D.starts true).card=k ∧ (D.starts false).card=k ∧
    ∀ t : D.Gate, (D.room t.val).card=D.numContact t + D.numRegion t := by
  have n : 2 ≤ k := by omega
  letI := D.area_non n lo
  have g := D.gates_lower n lo
  have s := D.separated n lo
  have h : 4 < Fintype.card D.Gate := by omega
  have v := (D.certificate s h).optimal hk lo ((D.explicit_area s h).trans eq)
  refine ⟨v.1,v.2.1,fun t => ?_⟩
  have z : (∑ t : D.Gate, ((D.room t.val).card-(D.numContact t+D.numRegion t)))=0 := v.2.2
  have m := Finset.sum_eq_zero_iff_of_nonneg (s:=(univ : Finset D.Gate))
    (f:=fun t => (D.room t.val).card-(D.numContact t+D.numRegion t)) (fun _ _ => Nat.zero_le _)
  have a := m.mp z t (mem_univ _)
  exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp a) (D.terminal_cap t)
end Hex.Honey.World
