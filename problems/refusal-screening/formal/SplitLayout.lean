import SplitScopes
import SplitGap

/-! The six parameter ranges and the lower bound for the rounding term. -/
namespace Screening.Split.Packet

def Layout (b : Band) (l d : ℕ) : Prop :=
  match b with
  | .one => l=2 ∧ d=1
  | .two => l=3 ∧ d=2
  | .three => l=3 ∧ d=3
  | .four => l=4 ∧ d=4
  | .odd => 4 ≤ l ∧ d+3=2*l
  | .even => 4 ≤ l ∧ d+2=2*l

variable {b : Band} {l d m t s x : ℕ}

theorem layout_exists (h : 1 ≤ d) : ∃ b l, Layout b l d := by
  by_cases v : d≤4
  · rcases (show d=1 ∨ d=2 ∨ d=3 ∨ d=4 by omega) with rfl|rfl|rfl|rfl
    · exact ⟨.one,2,rfl,rfl⟩
    · exact ⟨.two,3,rfl,rfl⟩
    · exact ⟨.three,3,rfl,rfl⟩
    · exact ⟨.four,4,rfl,rfl⟩
  by_cases e : d%2=0
  · exact ⟨.even,(d+2)/2,by omega,by omega⟩
  exact ⟨.odd,(d+3)/2,by omega,by omega⟩

theorem Layout.parameters (h : Layout b l d) :
    ∃ i : ℕ, bandL rat b i = l ∧ bandD rat b l = d := by
  use l-4
  cases b <;> simp only [Layout] at h
  all_goals first
    | obtain ⟨rfl,rfl⟩ := h
      norm_num [bandL,bandD,rat]
    | simp only [bandL,bandD,rat,Nat.cast_sub h.1]
      push_cast
      have hd := congrArg (fun x : ℕ => (x:ℚ)) h.2
      push_cast at hd
      constructor <;> linarith

theorem Layout.large (h : Layout b l d) (hx : l<x) :
    4+d ≤ 2*x := by
  cases b <;> simp only [Layout] at h <;> omega

def exactEta (d m t : ℚ) := 24*m*((d-2*m)*t+2)

theorem Layout.eta_lower (h : Layout b l d) (ht : (4:ℚ) ≤ t)
    (ml : 4*m ≤ d+2) (mu : d ≤ 4*m+1) :
    eta rat b d t ≤ exactEta d m t := by
  have a : 4*(m:ℚ) ≤ d+2 := by exact_mod_cast ml
  have c : (d:ℚ) ≤ 4*m+1 := by exact_mod_cast mu
  have lo : 3*((d:ℚ)*d-4)*t + 12*(d+2) ≤ exactEta d m t := by
    have nn := mul_nonneg (show 0 ≤ (d:ℚ)-4*m+2 by linarith)
      (show 0 ≤ (2-((d:ℚ)-4*m))*t-4 by nlinarith)
    unfold exactEta
    linarith only [nn]
  cases b <;> simp only [Layout] at h
  · have z : m=0 := by omega
    simp [eta,exactEta,rat,z]
  all_goals first
    | simpa [eta,rat] using lo
    | have z : m=1 := by omega
      simp [eta,exactEta,rat,z]

theorem basic_eta (ht : (4:ℚ) ≤ t) (ml : 4*m ≤ d+2) :
    0 ≤ exactEta d m t := by
  have c : 2*m ≤ d := by omega
  have a : 2*(m:ℚ) ≤ d := by exact_mod_cast c
  unfold exactEta
  have p : 0 ≤ (d:ℚ)-2*m := sub_nonneg.mpr a
  positivity

theorem curve_loss (ht : 4 ≤ t) (hd : t+d=2*s+1) (bm : best t s=m+1) :
    loss rat x d t (exactEta d m t) 0 =
      24*t*(2*(Wide.curve t (s+2) (best t s)-Wide.curve t (s+2) ((x:ℚ)+1))) := by
  have tq : 0 < (t:ℚ) := by exact_mod_cast (by omega : 0 < t)
  have e : (t:ℚ)+d=2*s+1 := by exact_mod_cast hd
  rw [bm]
  unfold loss rat exactEta Wide.curve
  push_cast
  rw [show (d:ℚ)=2*s+1-t by linarith]
  field_simp
  ring

end Screening.Split.Packet
