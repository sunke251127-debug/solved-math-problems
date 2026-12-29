import SpreadInside

/-! Read the whole word when there are exactly two positive letters. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

theorem edge42 (ha : 0<a) (hb : 0<b) (l : y+a=i+j+b)
    (e : spread 4 4 2 (q^0) (q^a) (q^y) = spread 4 4 2 (q^i) (q^b) (q^j)) :
    Swap 0 y i j ∧ a=b := by
  rcases left_zero (zeros42 ha hb e) with ⟨rfl,_⟩|⟨rfl,_⟩
  · have p := spread_left clear42 (by omega) e
    exact ⟨.inl ⟨rfl,p.1⟩,p.2⟩
  rw [spread_turn 4 4 2 (q^i)] at e
  have p := spread_left clear42 (by omega) e
  exact ⟨.inr ⟨rfl,p.1⟩,p.2⟩

theorem solve42 (ha : 0<a) (hb : 0<b) (l : x+y+a=i+j+b)
    (e : spread 4 4 2 (q^x) (q^a) (q^y) = spread 4 4 2 (q^i) (q^b) (q^j)) :
    Swap x y i j ∧ a=b := by
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · exact edge42 ha hb (by omega) e
  rcases Nat.eq_zero_or_pos y with rfl|hy
  · rw [spread_turn 4 4 2 (q^x)] at e
    have h := edge42 ha hb (by omega) e
    unfold Swap at *
    omega
  have h := no_zero hx hy (zeros42 ha hb e)
  exact inside42 hx hy h.1 h.2 ha hb e

theorem solve63 (ha : 0<a) (hb : 0<b) (l : x+y+a=i+j+b)
    (e : spread 6 4 3 (q^x) (q^a) (q^y) = spread 6 4 3 (q^i) (q^b) (q^j)) :
    x=i ∧ y=j ∧ a=b := by
  have k := zeros63 ha hb e
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · have r := k.1.mp rfl
    subst i
    exact ⟨rfl,spread_left clear43 (by omega) e⟩
  rcases Nat.eq_zero_or_pos y with rfl|hy
  · have r := k.2.mp rfl
    subst j
    rw [spread_turn 6 4 3,spread_turn 6 4 3] at e
    have p := spread_left clear63 (by omega) e
    exact ⟨p.1,rfl,p.2⟩
  exact inside63 hx hy (by omega) (by omega) ha hb e

theorem split_equal (l : (duo x 1 a 1 y).length=(duo i 1 b 1 j).length)
    (e : excess (duo x 1 a 1 y)=excess (duo i 1 b 1 j)) :
    duo x 1 a 1 y=duo i 1 b 1 j ∨ duo x 1 a 1 y=(duo i 1 b 1 j).reverse := by
  rw [split_form,split_form,l] at e
  rw [duo_len,duo_len] at l
  obtain ⟨p,u⟩ := solve42 (Nat.succ_pos _) (Nat.succ_pos _) (by omega) (add_left_cancel e)
  have v : a=b := by omega
  subst b
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl rfl
  exact .inr duo_rev.symm

theorem double_equal (l : (duo x 2 a 1 y).length=(duo i 2 b 1 j).length)
    (e : excess (duo x 2 a 1 y)=excess (duo i 2 b 1 j)) :
    duo x 2 a 1 y=duo i 2 b 1 j := by
  rw [double_form,double_form,l] at e
  rw [duo_len,duo_len] at l
  obtain ⟨rfl,rfl,u⟩ := solve63 (Nat.succ_pos _) (Nat.succ_pos _) (by omega) (add_left_cancel e)
  rw [show a=b by omega]

end
end Hex.Honey.Low
