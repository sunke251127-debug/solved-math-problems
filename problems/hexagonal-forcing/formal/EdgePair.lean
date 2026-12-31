import EdgeOrder
import EdgeLines

/-! The sharp pair and all possibilities up to exchange. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

def Couple {α : Type} (x y a b : α) : Prop :=
  x=a ∧ y=b ∨ x=b ∧ y=a

theorem Couple.flip {α : Type} {x y a b : α} (h : Couple x y a b) : Couple y x a b :=
  h.elim (fun p => .inr p.symm) (fun p => .inl p.symm)

theorem Couple.map {α β : Type} {x y a b : α} (h : Couple x y a b)
    (f : α → β) : Couple (f x) (f y) (f a) (f b) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

theorem Couple.dist (h : Couple e f r s) : |e-f|=|r-s| := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact abs_sub_comm _ _

theorem Steep.sharp (h : Steep r s) (p : 0<n) :
    |point r s (slot n) (n-slot n)-point r s (slot n+1) (n-(slot n+1))|=line n r s := by
  rcases slots p with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [line_even,slot,show (2*a+2-1)/2=a by omega,point_diff (n:=2*a+2)
      (by omega) (by omega) (by omega),show 2*a+2-(a+1)=a+1 by omega,
      show a+1-a=1 by omega,pow_one,pow_succ]
    have b := mul_nonneg (mul_nonneg h.jump.le (sub_nonneg.mpr q_lt.le)) (base_nonneg a)
    rw [abs_of_nonneg (by linarith only [b])]
    ring
  rw [line_odd,slot,show (2*a+1-1)/2=a by omega,point_diff (n:=2*a+1)
    (by omega) (by omega) (by omega),show 2*a+1-(a+1)=a by omega,
    show a+1-a=1 by omega,pow_one]
  have b := mul_nonneg (mul_nonneg h.gap.le (sub_nonneg.mpr q_lt.le)) (base_nonneg a)
  rw [abs_of_nonpos (by linarith only [b])]
  ring

theorem Steep.candidates (h : Steep r s) (l : a+y=n) (k : b+j=n)
    (d : |point r s a y-point r s b j|≤line n r s) :
    a=b ∨ Couple a b (slot n) (slot n+1) := by
  rcases lt_trichotomy a b with t|t|t
  · exact .inr (.inl (h.place l k t d))
  · exact .inl t
  rw [abs_sub_comm] at d
  exact .inr (.inr (h.place k l t d).symm)

theorem Steep.only (h : Steep r s) (p : 0<n) (l : a+y=n) (k : b+j=n)
    (t : g≤line n r s) (d : |point r s a y-point r s b j|≤g) :
    a=b ∨ (Couple a b (slot n) (slot n+1) ∧ line n r s=g) := by
  rcases h.candidates l k (d.trans t) with w|w
  · exact .inl w
  refine .inr ⟨w,le_antisymm ?_ t⟩
  have z := (w.map (fun u => point r s u (n-u))).dist
  rw [show y=n-a by omega,show j=n-b by omega] at d
  rw [← h.sharp p,← z]
  exact d

end
end Hex.Honey.Low
