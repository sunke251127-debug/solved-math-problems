import TightCarry
import TightSide
import PowerStep

/-! Four positive gaps. Equal prefixes force both unordered pairs, then the paired sums force a common orientation. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

theorem four_last (h : Inner x a b y) (g : Inner i c d j)
    (f : Before t x i) (r : Before t y j) (u : Before t a c) (v : Before t b d)
    (l : x+y+a+b=n) (m : i+j+c+d=n) (y₁ : n≤2*t+2) :
    x=i ∧ y=j ∧ a=c ∧ b=d := by
  obtain ⟨_,_,_,_⟩ := h
  obtain ⟨_,_,_,_⟩ := g
  unfold Before at *
  omega

theorem four_last_swap (h : Inner x a b y) (g : Inner i c d j)
    (f : Match t x y i j) (r : Match t a b c d)
    (l : x+y+a+b=n) (m : i+j+c+d=n) (y₁ : n≤2*t+2) :
    Swap x y i j ∧ Swap a b c d := by
  rcases f with ⟨f,w⟩|⟨f,w⟩ <;> rcases r with ⟨r,k⟩|⟨r,k⟩
  · obtain ⟨X,Y,C,D⟩ := four_last h g f w r k l m y₁
    exact ⟨.inl ⟨X,Y⟩,.inl ⟨C,D⟩⟩
  · obtain ⟨X,Y,C,D⟩ := four_last h ⟨g.l,g.g,g.f,g.r⟩ f w r k l (by omega) y₁
    exact ⟨.inl ⟨X,Y⟩,.inr ⟨C,D⟩⟩
  · obtain ⟨X,Y,C,D⟩ := four_last h ⟨g.r,g.f,g.g,g.l⟩ f w r k l (by omega) y₁
    exact ⟨.inr ⟨X,Y⟩,.inl ⟨C,D⟩⟩
  obtain ⟨X,Y,C,D⟩ := four_last h ⟨g.r,g.g,g.f,g.l⟩ f w r k l (by omega) y₁
  exact ⟨.inr ⟨X,Y⟩,.inr ⟨C,D⟩⟩

theorem Swap.pow_sum (s : Swap x y i j) : q^x+q^y=q^i+q^j := by
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact add_comm _ _

theorem Swap.pow_prod (s : Swap x y i j) : q^x*q^y=q^i*q^j := by
  rw [← pow_add,← pow_add,s.sum]

theorem mix_orientation (s : Swap x y i j) (z : Swap a b c d) :
    mix (q^x) (q^a) (q^b) (q^y)-mix (q^i) (q^c) (q^d) (q^j)=
      K*(q^(x+a)+q^(y+b)-(q^(i+c)+q^(j+d))) := by
  rw [err_link]
  unfold err
  rw [s.pow_sum,s.pow_prod,z.pow_sum,z.pow_prod]
  ring

theorem tight_inner (h : Inner x a b y) (g : Inner i c d j)
    (lf : x+y+a+b=n) (lg : i+j+c+d=n)
    (e : Tight n 50 (mix (q^x) (q^a) (q^b) (q^y)-mix (q^i) (q^c) (q^d) (q^j))) :
    mix (q^x) (q^a) (q^b) (q^y)=mix (q^i) (q^c) (q^d) (q^j) := by
  have state (t : ℕ) (u : 2*t+1≤n) :
      Match t x y i j ∧ Match t a b c d ∧ Match t (x+a) (y+b) (i+c) (j+d) := by
    induction t with
    | zero => exact ⟨Match.zero _ _ _ _,Match.zero _ _ _ _,Match.zero _ _ _ _⟩
    | succ t ih =>
      obtain ⟨f,p,l⟩ := ih (by omega)
      have hy : -1≤hits t a b c d ∧ hits t a b c d≤1 := by
        have r := tight_carry h g f p l lg e
        have v := tight_carry g h f.flip p.flip l.flip lf e.flip
        rw [hits_flip t a b c d] at v
        have := hits_bounds t a b c d
        omega
      have z := tight_free _ _ _ (hits_bounds t x y i j) hy
        (hits_bounds t (x+a) (y+b) (i+c) (j+d)) (tight_digit h g f p l (e.early u))
      exact ⟨f.more z.1,p.more z.2.1,l.more z.2.2⟩
  have p : 2≤n := by have := h.f;have := h.g;omega
  obtain ⟨f,w,_⟩ := state ((n-1)/2) (by omega)
  obtain ⟨x₁,y₁⟩ := four_last_swap h g f w lf lg (by omega)
  rw [mix_orientation x₁ y₁] at e
  have a₁ : 0<K := by unfold K;linarith only [q_pos]
  have a₂ : (50/10:ℝ)<K*(97/100) := by unfold K;linarith only [q_low]
  have z := tight_powers a₁ (by norm_num;linarith only [a₂]) p (by omega) (by omega) e
  rw [← sub_eq_zero,mix_orientation x₁ y₁,z,sub_self,mul_zero]

end
end Hex.Honey.Low
