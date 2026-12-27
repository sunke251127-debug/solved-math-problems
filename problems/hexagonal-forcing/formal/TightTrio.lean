import TightMix

/-! No two different three-site values attain or undercut the target gap. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem tight_both (ha : 0<a) (hb : 0<b) (l : a+b=n) (k : c+d=n)
    (e : Tight n 50 (mix (q^0) (q^a) (q^b) (q^0)-mix (q^0) (q^c) (q^d) (q^0))) :
    mix (q^0) (q^a) (q^b) (q^0)=mix (q^0) (q^c) (q^d) (q^0) := by
  have p : q^a*q^b=q^c*q^d := by rw [← pow_add,← pow_add,l,k]
  have h : 10<K-R-18*q+S*q := by
    unfold K R S
    linarith only [q_low,q_high,q2.2]
  have y : mix (q^0) (q^a) (q^b) (q^0)-mix (q^0) (q^c) (q^d) (q^0)=
      (K-R-18*q+S*q)*(q^a+q^b-(q^c+q^d)) := by
    simp only [mix,pow_zero,p]
    ring
  rw [y] at e
  have z := tight_powers (r:=K-R-18*q+S*q) (by linarith only [h])
    (by norm_num;linarith only [h]) (by omega) l k e
  rw [← sub_eq_zero,y,z,sub_self,mul_zero]

theorem tight_wall (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (l : y+a+b=n) (k : j+c+d=n) (p : 3≤n)
    (e : Tight n 50 (mix (q^0) (q^a) (q^b) (q^y)-mix (q^0) (q^c) (q^d) (q^j))) :
    mix (q^0) (q^a) (q^b) (q^y)=mix (q^0) (q^c) (q^d) (q^j) := by
  have g := left_zero (close_mix ha hb hc hd (e.zero p))
  rcases Nat.eq_zero_or_pos y with rfl|hy
  · have u : j=0 := by omega
    subst j
    exact tight_both ha hb (by omega) (by omega) e
  exact tight_one hy (by omega) ha hb hc hd l k e

theorem tight_edge (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (l : y+a+b=n) (k : i+j+c+d=n) (p : 3≤n)
    (e : Tight n 50 (mix (q^0) (q^a) (q^b) (q^y)-mix (q^i) (q^c) (q^d) (q^j))) :
    mix (q^0) (q^a) (q^b) (q^y)=mix (q^i) (q^c) (q^d) (q^j) := by
  rcases left_zero (close_mix ha hb hc hd (e.zero p)) with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact tight_wall ha hb hc hd l (by omega) p e
  rw [mix_turn (q^i) (q^c) (q^d)] at e ⊢
  exact tight_wall ha hb hd hc l (by omega) p e

theorem tight_mix (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (l : x+y+a+b=n) (k : i+j+c+d=n) (p : 3≤n)
    (e : Tight n 50 (mix (q^x) (q^a) (q^b) (q^y)-mix (q^i) (q^c) (q^d) (q^j))) :
    mix (q^x) (q^a) (q^b) (q^y)=mix (q^i) (q^c) (q^d) (q^j) := by
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · exact tight_edge ha hb hc hd (by omega) k p e
  rcases Nat.eq_zero_or_pos y with rfl|hy
  · rw [mix_turn (q^x) (q^a) (q^b)] at e ⊢
    exact tight_edge hb ha hc hd (by omega) k p e
  have r := no_zero hx hy (close_mix ha hb hc hd (e.zero p))
  exact tight_inner ⟨hx,ha,hb,hy⟩ ⟨r.1,hc,hd,r.2⟩ l k e

theorem tight_trio (p : 3≤n) (l : (trio x a b y).length=n+1) (k : (trio i c d j).length=n+1)
    (e : |excess (trio x a b y)-excess (trio i c d j)|≤scaleD n (distThree n)) :
    excess (trio x a b y)=excess (trio i c d j) := by
  rw [trio_form,trio_form,l,k,add_sub_add_left_eq_sub] at e
  rw [trio_form,trio_form,l,k]
  rw [trio_len] at l k
  exact congrArg (_+·) (tight_mix (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
    (Nat.succ_pos _) (by omega) (by omega) p (tight_three (by omega) e))

end
end Hex.Honey.Low
