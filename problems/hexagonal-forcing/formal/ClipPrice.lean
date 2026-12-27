import ClipBridge
import WeightedRare

/-! The per-region target is a lower bound on the cost with arbitrary
shared inactive terminals given for free. Nonpositive weights may even be
given when active. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate}
variable {v u : V} {b : D.Block} {X : Finset V} {f : State}

variable {s : D.Block → Bool} {c : Bool} {P : Finset D.Block}
noncomputable def payPorts (i : D.Area) (s : D.Block → Bool) (c : Bool) :=
  (D.ports c i).filter fun b => s b=c ∧ 0<D.weight c i b

noncomputable def paySet (i : D.Area) (s : D.Block → Bool) :=
  D.extras i s ∪ (D.payPorts i s true ∪ D.payPorts i s false)

theorem mem_paySet : b ∈ D.paySet i s ↔ b ∈ D.sites i ∧ (D.Alone i b ∧ D.Extra s b ∨
    b ∈ D.starts (s b) ∧ 0<D.weight (s b) i b) := by
  simp only [paySet,payPorts,extras,mem_union,mem_filter,D.atPort]
  cases s b <;> simp only [Bool.false_eq_true,Bool.true_eq_false,false_and,true_and,
    and_false,false_or,or_false] <;> tauto

theorem pay_pin (m : b ∈ D.paySet i s) : b ∈ D.sites i ∧ b ∈ pins D.le s :=
  (D.mem_paySet.mp m).imp_right (fun r => r.elim (fun v => v.2.1)
    (fun w => D.active_pin w.1))

theorem pay_price (hk : 3 ≤ k) (a : Optimal D.A k) (i : D.Area) (s : D.Block → Bool)
    (m : D.OnSites i s) : D.target i ≤ ((D.paySet i s).card:ℤ) := by
  have eq := a.2.2.1
  have u := D.actual_tight (by omega) (by rw [eq];exact a.2.2.2)
  rw [eq] at u
  have d := D.separated (show 2 ≤ k by omega)
    (show Lower (OrderStates D.le) k from eq ▸ D.firm (witness_iff D.A))
  have t := (D.weighted_test d u.1 u.2.1).mp eq i s m
  have w := (D.optimal_weights hk eq a.2.2.2).2.2.2.2
  have count (c : Bool) :
      (∑ b ∈ D.ports c i, if s b=c then D.weight c i b else 0) ≤
        ((D.payPorts i s c).card:ℤ) := by
    have y : ((D.payPorts i s c).card:ℤ) = ∑ b ∈ D.ports c i,
        if s b=c ∧ 0<D.weight c i b then (1:ℤ) else 0 := by
      rw [← sum_filter]
      simp [payPorts]
    rw [y]
    refine sum_le_sum fun b l => ?_
    have := w c i b l
    by_cases z : s b=c
    · by_cases y : 0<D.weight c i b
      · simpa [z,y] using this
      simp only [z,y,and_false,if_true,if_false]
      exact le_of_not_gt y
    simp [z]
  have g : Disjoint (D.payPorts i s true) (D.payPorts i s false) :=
    disjoint_left.mpr fun _ x y => Bool.noConfusion
      ((mem_filter.mp x).2.1.symm.trans (mem_filter.mp y).2.1)
  have z : Disjoint (D.extras i s) (D.payPorts i s true ∪ D.payPorts i s false) := by
    apply disjoint_left.mpr
    intro b y q
    apply (mem_filter.mp y).2.2.2
    rcases mem_union.mp q with n|n
    · rw [(mem_filter.mp n).2.1]
      exact (D.atPort.mp (mem_filter.mp n).1).2
    rw [(mem_filter.mp n).2.1]
    exact (D.atPort.mp (mem_filter.mp n).1).2
  have p (b : D.Block) : bitZ (s b)*D.weight true i b =
      if s b=true then D.weight true i b else 0 := by cases s b <;> simp [bitZ]
  have q (b : D.Block) : (1-bitZ (s b))*D.weight false i b =
      if s b=false then D.weight false i b else 0 := by cases s b <;> simp [bitZ]
  simp only [score,p,q] at t
  rw [paySet,card_union_of_disjoint z,card_union_of_disjoint g]
  have := count true
  have := count false
  omega

theorem pay_observe (g : OrderStates D.le s)
    (r : ∀ t, OrderStates D.le t → Agrees P s t → Agrees (D.sites i) s t) :
    D.paySet i s ⊆ P := by
  have y : Identifies (OrderStates D.le) s (P ∪ (univ \ D.sites i)) := by
    intro t a e
    have x := r t a (fun _ m => e _ (mem_union_left _ m))
    funext b
    by_cases m : b ∈ D.sites i
    · exact (x _ m).symm
    exact (e _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,m⟩))).symm
  intro b m
  obtain ⟨d,u⟩ := D.pay_pin m
  exact (mem_union.mp ((D.law.pin_iff g _).mp y u)).resolve_right (fun z => (mem_sdiff.mp z).2 d)

end Hex.Honey.World
