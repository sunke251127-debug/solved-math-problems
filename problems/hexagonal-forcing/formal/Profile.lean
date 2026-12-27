import EdgeWeight

/-! Nine region types, recorded without reference to a catalogue of cells.
The code 0 means the four-port hub, and 4 means the other four-port type. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}

noncomputable def tag (i : D.Area) : ℕ :=
  if (D.figures i).q=4 ∧ (D.figures i).D=0 then 0 else (D.figures i).q

noncomputable def tagBit (u : ℕ) (i : D.Area) : ℕ := if D.tag i=u then 1 else 0
noncomputable def qty (u : ℕ) := ∑ i, D.tagBit u i

theorem qty_card (u : ℕ) : D.qty u=(univ.filter (fun i => D.tag i=u)).card := by
  simp [qty,tagBit]

theorem target_cap (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (i : D.Area) :
    2*D.target i ≤ (D.figures i).q := by
  have a := D.separated (by omega) l
  obtain ⟨_,x,y⟩ := D.side_totals hk l z
  have h (c) := (D.target_bound a l x y (D.outer_region (by omega) l z i).2.2 c).1
  have := D.ports_count a i true
  have := h true
  have := h (!true)
  omega

set_option maxHeartbeats 800000 in
theorem component_price (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (i : D.Area) :
    D.tagBit 0 i+D.tagBit 6 i+D.tagBit 2 i+D.tagBit 4 i+D.tagBit 5 i+D.tagBit 7 i+D.tagBit 8 i+D.tagBit 10 i+D.tagBit 12 i=1 ∧
      2*D.tagBit 2 i+2*D.tagBit 4 i+D.tagBit 5 i+D.tagBit 7 i=(D.figures i).D ∧
      4*D.tagBit 0 i+6*D.tagBit 6 i+2*D.tagBit 2 i+4*D.tagBit 4 i+5*D.tagBit 5 i+7*D.tagBit 7 i+8*D.tagBit 8 i+10*D.tagBit 10 i+12*D.tagBit 12 i=(D.figures i).q ∧
      ↑(2*D.tagBit 2 i+3*D.tagBit 4 i+2*D.tagBit 5 i+3*D.tagBit 7 i+D.tagBit 8 i+2*D.tagBit 10 i+3*D.tagBit 12 i : ℕ) ≤ D.gap i := by
  have := D.target_cap hk l z i
  have h := (D.gap_rule hk l z i).1
  have g := (D.outer_region (by omega) l z i).2.1
  unfold gap at *
  unfold Region.listed at g
  rcases g with ⟨a,b,_⟩|⟨_,_,⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩|
    ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b,_⟩⟩ <;>
    simp [tagBit,tag,a,b] at * <;> omega

theorem profile_ledger (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) :
    D.qty 0+D.qty 6+D.qty 2+D.qty 4+D.qty 5+D.qty 7+D.qty 8+D.qty 10+D.qty 12=Fintype.card D.Area ∧
      2*D.qty 2+2*D.qty 4+D.qty 5+D.qty 7=∑ i,(D.figures i).D ∧
      4*D.qty 0+6*D.qty 6+2*D.qty 2+4*D.qty 4+5*D.qty 5+7*D.qty 7+8*D.qty 8+10*D.qty 10+12*D.qty 12=∑ i,(D.figures i).q ∧
      2*D.qty 2+3*D.qty 4+2*D.qty 5+3*D.qty 7+D.qty 8+2*D.qty 10+3*D.qty 12≤ (k-3)%4 := by
  have h (i : D.Area) := D.component_price hk l z i
  have a := sum_congr (s₁:=(univ : Finset D.Area)) rfl (fun i _ => (h i).1)
  have b := sum_congr (s₁:=(univ : Finset D.Area)) rfl (fun i _ => (h i).2.1)
  have c := sum_congr (s₁:=(univ : Finset D.Area)) rfl (fun i _ => (h i).2.2.1)
  have d := sum_le_sum (s:=(univ : Finset D.Area)) (fun i _ => (h i).2.2.2)
  rw [D.gaps hk l z] at d
  simp only [← Nat.cast_sum, Nat.cast_le] at d
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one,
    card_univ] at a b c d
  exact ⟨a,b,c,d⟩
end Hex.Honey.World
