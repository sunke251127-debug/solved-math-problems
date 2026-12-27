import UnitTransmit

/-! Regions of gap zero or one can be sent towards any chosen
root. Only the weights in the sending region have to be nonnegative. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


theorem normal_hub (a : D.Separated) (small : D.HubRows i) (p : t ∈ D.joint i) (b : D.StandardHub i)
    (z : D.InOrder i t d) : ∃ w, D.Sent i t d w := by
  obtain ⟨u,h,g⟩ := D.standard_pair a b p
  have n : t ≠ u := fun e => h (e ▸ rfl)
  have q : u ∈ D.joint i := by simp [g]
  have c : (D.joint i).erase t={u} := by simp [g,n]
  have e := (z u (mem_erase.mpr ⟨n.symm,q⟩)).2.mp (D.standard_slot a b q).1
  let w := Mark.mk false ((d u).height+1)
  refine ⟨w,?_,?_,?_⟩
  · simp only [Sends,c,sum_singleton,w,Mark.length,e]
    simp only [Bool.toNat_true,Bool.toNat_false]
    omega
  · rw [(D.standard_slot a b p).1]
    exact by change (0:ℤ)=1 ↔ false=true;decide
  have m : D.weights d ((D.joint i).erase t)=D.receive u (Y 0 (d u).height) := by
    funext s
    rw [c,weights,prod_singleton,Mark.vec,e,if_pos rfl]
  have k : D.reply i t (D.weights d ((D.joint i).erase t))=w.vec := by
    rw [m,D.hub_reply small q p (Ne.symm h)]
    rfl
  rw [k]
  exact ⟨⟨le_rfl,le_rfl⟩,⟨fun _ v => (v b.1).elim,fun _ => rfl⟩⟩

theorem normal_six (a : D.Separated) (large : D.SmallRows i ∨ D.LargeRows i) (p : t ∈ D.joint i) (b : D.StandardSix i)
    (z : D.InOrder i t d) : ∃ w, D.Sent i t d w := by
  have n : i ∉ D.hubs := fun v => by have := (D.atHub.mp v).1;have := b.1;omega
  have h (u) (m : u ∈ D.joint i) : D.valence i u=1 :=
    ((b.2.2 _).2 _ (D.hue_port a (D.at_area.mpr (D.at_joint.mp m).1)))
  let R := (D.joint i).erase t
  have e (u) (m : u ∈ R) : (d u).odd=false := by
    have v := (z u m).2
    rw [h _ (mem_erase.mp m).2] at v
    exact Bool.eq_false_iff.mpr fun k => (by have := v.mpr k;omega)
  have c (u) (m : u ∈ R) : (d u).length=2*(d u).height := by
    simp [Mark.length,e u m]
  have g (u) (m : u ∈ R) : 0 < (d u).height := by
    have := (z u m).1
    rw [c u m] at this
    omega
  let w := Mark.mk true (∑ u ∈ R, (d u).height)
  refine ⟨w,?_,?_,?_⟩
  · rw [Sends,sum_congr rfl c,← mul_sum]
    exact add_comm _ _
  · exact iff_of_true (h _ p) rfl
  have r := large
  have m : Comparison (D.reply i t (D.feed (fun u => (d u).height) R))
      w.vec (D.StraightThrough i t R) :=
    D.local_compare r p (erase_subset ..) (notMem_erase _ _) g
  rw [D.small_weights d e]
  exact ⟨m.lower,m.equal.trans ((D.through_local r p).trans (imp_iff_right n).symm)⟩


noncomputable def fee (i : D.Area) := (D.gap i).toNat

def BestLight (i : D.Area) :=
  if D.gap i=0 then (i ∉ D.hubs → D.MinimalNode i) else D.Fits i (D.joint i)

def CanPass (i : D.Area) :=
  ∀ t ∈ D.joint i, ∀ d, D.InOrder i t d →
    ∃ w, D.Sends i t d w ∧ (D.valence i t=1 ↔ w.odd=true) ∧
      Comparison (D.reply i t (D.weights d ((D.joint i).erase t)))
        (times (2^D.fee i) w.vec) (D.BestLight i)

theorem can_pass (hk : 3≤k) (a : Optimal D.A k) (g : D.gap i≤1)
    (h : ∀ t ∈ D.joint i, 0 ≤ D.valence i t) : D.CanPass i := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have s := D.separated (show 2 ≤ k by omega) l
  intro t p d b
  have v := D.gap_rule hk l z i
  by_cases x : D.gap i=0
  · have n : ∃ w, D.Sent i t d w := by
      rcases v.2.2 x with e|e
      · exact D.normal_hub s (D.hub_rows hk a e.1) p e b
      exact D.normal_six s (D.six_rows hk a e ⟨_,p⟩) p e b
    obtain ⟨w,m⟩ := n
    refine ⟨w,m.cost,m.parity,?_⟩
    simpa only [BestLight,x,if_true,fee,Int.toNat_zero,pow_zero,times,one_mul] using m.tests
  have q : D.gap i=1 := by have := v.1;omega
  have m := D.unit_node hk a s q h ⟨t,p⟩
  have y := D.debit_range hk l z (D.at_area.mpr (D.at_joint.mp p).1)
  have e : D.valence i t=0 ∨ D.valence i t=1 := by
    unfold debit at y
    have := h _ p
    omega
  have r := D.transmit_unit m p b e
  rw [BestLight,if_neg x,show 2^D.fee i=2 from by rw [fee,q];decide]
  exact r

end Hex.Honey.World
