import SignedTypes

/-! The least period remains 48 when the action on vertex colours is recorded, but the first order in the periodic range moves from four to five. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

variable {r : ℕ} {s : Bool}

def SignRepeats (m p : ℕ) :=
  ∀ k, m≤k → ∀ r b s, HasDetail (k+p) r b s ↔ HasDetail k r b s

theorem forget_sign : Occurs k r b ↔ ∃ s, HasDetail k r b s := by
  constructor
  · rintro ⟨A,a,y⟩
    by_cases w : AxisSign false A
    · exact ⟨true,A,a,y,iff_of_true w rfl⟩
    exact ⟨false,A,a,y,iff_of_false w (by simp)⟩
  rintro ⟨_,A,a,y,_⟩
  exact ⟨A,a,y⟩

theorem sign_periods (m p : ℕ) (h : 0<p) : SignRepeats m p ↔ 5≤m ∧ 48 ∣ p := by
  constructor
  · intro u
    have t : Repeats m p := by
      intro j l r b
      rw [forget_sign,forget_sign]
      exact exists_congr (u j l r b)
    obtain ⟨a,d⟩ := (periods m p h).mp t
    refine ⟨?_,d⟩
    by_contra! v
    have f := u 4 (by omega) 1 true true
    rw [detailed_spectrum (by omega),detailed_spectrum (by decide)] at f
    simp [Detailed,Allowed] at f
    omega
  rintro ⟨l,d⟩ j v r b s
  have a : 1≤j := by omega
  have x : 1≤j+p := by omega
  have f := period_of m p (by omega) d j v r b
  rw [spectrum x,spectrum a] at f
  have y : (j+p)%8=j%8 := by omega
  rw [detailed_spectrum x,detailed_spectrum a]
  simp only [Detailed,f,y,show 5≤j+p by omega,show 5≤j by omega]

instance detailedInst (k r : ℕ) (b s : Bool) : Decidable (Detailed k r b s) := by
  unfold Detailed
  infer_instance

def fineOptions : Finset (ℕ × Bool × Bool) :=
  {(1,false,false),(1,true,false),(1,true,true),(2,false,false),(2,true,true),
   (3,false,false),(3,true,false),(6,true,true)}

def details (k : ℕ) :=
  fineOptions.filter (fun p => Detailed k p.1 p.2.1 p.2.2)

theorem in_fine (w : Detailed k r b s) : (r,b,s) ∈ fineOptions := by
  have y := w.2
  rcases w.1 with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,rfl,_⟩ <;>
    first | (cases b <;> cases s <;> simp at y <;> decide) | (cases s <;> simp at y; decide)

theorem detail_listed (hk : 1≤k) :
    (r,b,s) ∈ details k ↔ HasDetail k r b s := by
  rw [detailed_spectrum hk,details,mem_filter]
  exact ⟨fun h => h.2,fun w => ⟨in_fine w,w⟩⟩

theorem fine_shift (m : 5≤k) : details k=details ((k-5)%48+5) := by
  let t := (k-5)%48+5
  have a : t≤k ∧ 5≤t ∧ 48 ∣ k-t := by unfold t;omega
  by_cases z : t=k
  · exact congrArg details z.symm
  have h := (sign_periods 5 (k-t) (by omega)).mpr ⟨le_rfl,a.2.2⟩ t a.2.1
  rw [show t+(k-t)=k by omega] at h
  change details k=details t
  apply Finset.ext
  rintro ⟨r,b,s⟩
  rw [detail_listed (by omega : 1≤k),detail_listed (by omega : 1≤t)]
  exact h r b s

end PointGroup

end Hex.Honey
