import TrineResult
import RoomTally

/-! Continue recording the valency of the positive-defect region even when there are no ternary terminals. Zero means there is no such region. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

variable {v n q r : ℕ}

def Crest (D : World) (q : ℕ) :=
  (q=0 ∧ ∀ i, (D.figures i).D=0) ∨
  ∃ i, 0<(D.figures i).D ∧ (D.figures i).q=q

def Census (D : World) (v n q : ℕ) :=
  (D.forks 3).card=v ∧ D.losses.card=n ∧ Crest D q

def RealCensus (k v n q : ℕ) := ∃ D : World, Optimal D.A k ∧ Census D v n q

def RootChoice (k q : ℕ) :=
  q=0 ∨ (5≤k ∧ (k%4=1 ∨ k%4=2) ∧ (q=2 ∨ q=5)) ∨
  (6≤k ∧ k%4=2 ∧ (q=4 ∨ q=7))

def CensusRule (k v n q : ℕ) :=
  if v=0 then n=0 ∧ RootChoice k q else JunctionRule k v n q

def debt (q : ℕ) : ℕ := if q=0 then 0 else if q=2 ∨ q=4 then 2 else 1

theorem crest_exists (D : World) : ∃ q, Crest D q := by
  by_cases h : ∀ i, (D.figures i).D=0
  · exact ⟨0,.inl ⟨rfl,h⟩⟩
  push Not at h
  obtain ⟨i,y⟩ := h
  exact ⟨_,.inr ⟨i,Nat.pos_of_ne_zero y,rfl⟩⟩

theorem crest_unique (hk : 3≤k) (a : Optimal D.A k)
    (h : Crest D q) (t : Crest D r) : q=r := by
  rcases h with ⟨rfl,z⟩|⟨i,h,rfl⟩ <;> rcases t with ⟨rfl,v⟩|⟨j,t,rfl⟩
  · rfl
  · exact False.elim (t.ne' (z j))
  · exact False.elim (h.ne' (v i))
  rw [D.positive_unique hk a h t]

theorem census_transfer (x : D.A=E.A) (g : Census D v n q) : Census E v n q := by
  refine ⟨(D.forks_same E x 3).symm.trans g.1,(D.losses_same E x).symm.trans g.2.1,?_⟩
  rcases g.2.2 with ⟨rfl,y⟩|⟨i,h,w⟩
  · refine .inl ⟨rfl,fun j => ?_⟩
    obtain ⟨i,rfl⟩ := (D.areaEquiv E x).surjective j
    rw [D.intrinsic_figures E x]
    exact y i
  exact .inr ⟨D.areaEquiv E x i,by rw [D.intrinsic_figures E x];exact h,
    by rw [D.intrinsic_figures E x];exact w⟩

theorem positive_mode (hk : 3≤k) (a : Optimal D.A k) (f : 0<v) :
    Census D v n q ↔ D.JunctionMode v n q := by
  constructor
  · rintro ⟨m,b,h⟩
    refine ⟨m,b,.inr ⟨f,?_⟩⟩
    rcases h with ⟨_,y⟩|z
    · obtain ⟨t,u⟩ := card_pos.mp (show 0<(D.forks 3).card from m.symm ▸ f)
      obtain ⟨i,p,_⟩ := D.ternary_root hk a u
      exact False.elim (p.ne' (y i))
    exact z
  rintro ⟨m,b,x|⟨_,y⟩⟩
  · omega
  exact ⟨m,b,.inr y⟩

theorem via_junction (hk : 3≤k) (f : 0<v) :
    RealCensus k v n q ↔ JunctionRule k v n q := by
  rw [← junction_exact (by omega : 1≤k)]
  constructor
  · rintro ⟨D,a,y⟩
    exact ⟨_,a,D,rfl,(positive_mode hk a f).mp y⟩
  rintro ⟨_,a,D,rfl,y⟩
  exact ⟨_,a,(positive_mode hk a f).mpr y⟩

end Grow.Rooms

end Hex.Honey
