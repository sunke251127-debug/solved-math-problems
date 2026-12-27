import MarkUpdate

/-! Transmit the exact four-end message or compare a six-end message
on the full cone. The comparison records its complete equality case. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}
variable {r : D.Area} {d₀ : D.Gate → Branch.Mark} {w : Branch.Mark}

theorem send_hub (a : D.Rooted r) (p : t ∈ D.joint i) (b : D.StandardHub i)
    (z : D.InOrder i t d₀) : ∃ w, D.Sent i t d₀ w := by
  obtain ⟨u,h,g⟩ := D.standard_pair a.sep b p
  have n : t ≠ u := fun e => h (e ▸ rfl)
  have q : u ∈ D.joint i := by simp [g]
  have c : (D.joint i).erase t={u} := by simp [g,n]
  have e := (z u (mem_erase.mpr ⟨n.symm,q⟩)).2.mp (D.standard_slot a.sep b q).1
  let w := Mark.mk false ((d₀ u).height+1)
  refine ⟨w,?_,?_,?_⟩
  · simp only [Sends,c,sum_singleton,w,Mark.length,e]
    simp only [Bool.toNat_true,Bool.toNat_false]
    omega
  · rw [(D.standard_slot a.sep b p).1]
    exact by change (0:ℤ)=1 ↔ false=true;decide
  have m : D.weights d₀ ((D.joint i).erase t)=D.receive u (Y 0 (d₀ u).height) := by
    funext s
    rw [c,weights,prod_singleton,Mark.vec,e,if_pos rfl]
  have k : D.reply i t (D.weights d₀ ((D.joint i).erase t))=w.vec := by
    rw [m,D.hub_reply (a.small _ b.1) q p (Ne.symm h)]
    rfl
  rw [k]
  exact ⟨⟨le_rfl,le_rfl⟩,⟨fun _ v => (v b.1).elim,fun _ => rfl⟩⟩

theorem send_six (a : D.Rooted r) (p : t ∈ D.joint i) (b : D.StandardSix i)
    (z : D.InOrder i t d₀) : ∃ w, D.Sent i t d₀ w := by
  have n : i ∉ D.hubs := fun v => by have := (D.atHub.mp v).1;have := b.1;omega
  have h (u) (m : u ∈ D.joint i) : D.valence i u=1 :=
    ((b.2.2 _).2 _ (D.hue_port a.sep (D.at_area.mpr (D.at_joint.mp m).1)))
  let R := (D.joint i).erase t
  have e (u) (m : u ∈ R) : (d₀ u).odd=false := by
    have v := (z u m).2
    rw [h _ (mem_erase.mp m).2] at v
    exact Bool.eq_false_iff.mpr fun k => (by have := v.mpr k;omega)
  have c (u) (m : u ∈ R) : (d₀ u).length=2*(d₀ u).height := by
    simp [Mark.length,e u m]
  have g (u) (m : u ∈ R) : 0 < (d₀ u).height := by
    have := (z u m).1
    rw [c u m] at this
    omega
  let w := Mark.mk true (∑ u ∈ R, (d₀ u).height)
  refine ⟨w,?_,?_,?_⟩
  · rw [Sends,sum_congr rfl c,← mul_sum]
    exact add_comm _ _
  · exact iff_of_true (h _ p) rfl
  have r := a.big _ b
  have m : Comparison (D.reply i t (D.feed (fun u => (d₀ u).height) R))
      w.vec (D.StraightThrough i t R) :=
    D.local_compare r p (erase_subset ..) (notMem_erase _ _) g
  rw [D.small_weights d₀ e]
  exact ⟨m.lower,m.equal.trans ((D.through_local r p).trans (imp_iff_right n).symm)⟩

theorem send_ordinary (a : D.Rooted r) (y : i ≠ r) (p : t ∈ D.joint i)
    (z : D.InOrder i t d₀) : ∃ w, D.Sent i t d₀ w :=
  (a.kind i y).elim (fun h => D.send_hub a p h z) (fun h => D.send_six a p h z)

end Hex.Honey.World
