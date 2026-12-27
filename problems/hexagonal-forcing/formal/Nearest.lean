import EdgePair
import PowerStep

/-! Four explicit candidates. Second-edge keeping the double on the left means the single site touches the right end. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {x y i j a b c d t n : ℕ} {r s u : ℝ}

open Charge
variable {W L : List ℕ} {k m r' : ℕ}
variable {e f g : ℝ} {s' h' w : ℕ}

def neighbour (n : ℕ) := solo (n/2-1) 1 (n-n/2+1)
def edgeWord (n d a : ℕ) := duo 0 d (a-1) 1 (n-a)
def rearWord (n a : ℕ) := duo (n-a) 2 (a-1) 1 0

def stepSize (n : ℕ) : ℕ → ℕ
  | 1 => distOne n
  | 2 => distTwo n
  | 3 => distThree n
  | _ => 0

inductive Pick (n : ℕ) : ℕ → List ℕ → List ℕ → Prop where
  | middle : Pick n 1 (central n 1) (neighbour n)
  | split : Pick n 2 (edgeWord n 1 (slot n)) (edgeWord n 1 (slot n+1))
  | double : Pick n 3 (edgeWord n 2 (slot n)) (edgeWord n 2 (slot n+1))
  | rear (p : n%2=1) : Pick n 3 (rearWord n (slot n)) (rearWord n (slot n+1))

def Winners {α : Type} (n t : ℕ) (v : List ℕ → α) (z w : α) :=
  ∃ W L, Pick n t W L ∧ Couple z w (v W) (v L)

def Near (n t : ℕ) (e f : ℝ) : Prop := e=f ∨ Winners n t excess e f

theorem Near.flip (h : Near n t e f) : Near n t f e := by
  rcases h with z|⟨W,L,w,z⟩
  · exact .inl z.symm
  exact .inr ⟨W,L,w,z.flip⟩

theorem edge_on (l : a+1+y=n) : edgeWord n d (a+1)=duo 0 d a 1 y := by
  rw [edgeWord,show n-(a+1)=y by omega,Nat.add_sub_cancel]

theorem rear_on (l : a+1+y=n) : rearWord n (a+1)=duo y 2 a 1 0 := by
  rw [rearWord,show n-(a+1)=y by omega,Nat.add_sub_cancel]

theorem edge_pos (p : 3≤n) : 0<slot n ∧ slot n+1≤n := by unfold slot;omega

theorem edge_size (h : 0<a) (g : a≤n) (d : ℕ) : (edgeWord n d a).length=n+1 := by
  rw [edgeWord,duo_len]
  omega

theorem rear_size (h : 0<a) (g : a≤n) : (rearWord n a).length=n+1 := by
  rw [rearWord,duo_len]
  omega

theorem Pick.legal (h : Pick n t W L) (p : 3≤n) :
    W.length=n+1 ∧ L.length=n+1 ∧ W.sum=t ∧ L.sum=t := by
  obtain ⟨x,y⟩ := edge_pos p
  cases h with
  | middle =>
    refine ⟨central_length _ _,?_,central_sum _ _,?_⟩
    · rw [neighbour,solo_len];omega
    simp [neighbour,solo,run_sum]
  | split | double =>
    refine ⟨edge_size x (by omega) _,edge_size (by omega) y _,?_,?_⟩ <;>
      simp [edgeWord,duo,solo,run_sum]
  | rear u =>
    refine ⟨rear_size x (by omega),rear_size (by omega) y,?_,?_⟩ <;>
      simp [rearWord,duo,solo,run_sum]

end
end Hex.Honey.Low
