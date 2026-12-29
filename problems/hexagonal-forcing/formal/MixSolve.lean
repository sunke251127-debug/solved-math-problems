import MixInside
import MixEnd

/-! The three-site comparison including both possible boundary orientations. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

theorem mix_wall (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (l : y+a+b=j+c+d)
    (e : mix (q^0) (q^a) (q^b) (q^y) = mix (q^0) (q^c) (q^d) (q^j)) :
    Align 0 a b y 0 c d j := by
  have p := left_zero (zeros_mix ha hb hc hd e)
  unfold Align
  rcases Nat.eq_zero_or_pos y with rfl|hy
  · have u : j=0 := by omega
    subst j
    have z := mix_both (by omega) e
    unfold Swap at z
    omega
  have z := mix_one hy (by omega) ha hb hc hd l e
  omega

theorem mix_edge (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (l : y+a+b=i+j+c+d)
    (e : mix (q^0) (q^a) (q^b) (q^y) = mix (q^i) (q^c) (q^d) (q^j)) :
    Align 0 a b y i c d j := by
  rcases left_zero (zeros_mix ha hb hc hd e) with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact mix_wall ha hb hc hd (by omega) e
  rw [mix_turn (q^i) (q^c) (q^d)] at e
  have z := mix_wall ha hb hd hc (by omega) e
  unfold Align at *
  omega

theorem solve_mix (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (l : x+y+a+b=i+j+c+d)
    (e : mix (q^x) (q^a) (q^b) (q^y) = mix (q^i) (q^c) (q^d) (q^j)) :
    Align x a b y i c d j := by
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · exact mix_edge ha hb hc hd (by omega) e
  rcases Nat.eq_zero_or_pos y with rfl|hy
  · rw [mix_turn (q^x) (q^a) (q^b)] at e
    have z := mix_edge hb ha hc hd (by omega) e
    unfold Align at *
    omega
  have p := no_zero hx hy (zeros_mix ha hb hc hd e)
  exact mix_inner ⟨hx,ha,hb,hy⟩ ⟨p.1,hc,hd,p.2⟩ e

theorem trio_equal (l : (trio x a b y).length=(trio i c d j).length)
    (e : excess (trio x a b y)=excess (trio i c d j)) :
    trio x a b y=trio i c d j ∨ trio x a b y=(trio i c d j).reverse := by
  rw [trio_form,trio_form,l] at e
  rw [trio_len,trio_len] at l
  have z := solve_mix (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
    (Nat.succ_pos _) (by omega) (add_left_cancel e)
  unfold Align at z
  rcases z with ⟨rfl,h,g,rfl⟩|⟨rfl,h,g,rfl⟩
  · rw [show a=c by omega,show b=d by omega]
    exact .inl rfl
  · rw [show a=d by omega,show b=c by omega]
    exact .inr trio_rev.symm

end
end Hex.Honey.Low
