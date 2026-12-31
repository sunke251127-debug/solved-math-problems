import TideGap11
import TideGap12
import TideLimit
import TideLine
import TideSpecial
import TideParity

/-! Exact set of possible block increments, with nonnegative witnesses at every positive value. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores.Grading
open Grow.Rooms World
variable {D E : World} {r d l v j n b : ℕ}
set_option maxHeartbeats 4800000
variable {a b c t : ℤ}

def Available (t : ℤ) :=
  ∃ i j l : ℤ, Separates (i,j,l) ∧ pitch (i,j,l)=2*t

def PositiveMenu (t : ℤ) :=
  ∃ i j l : ℤ, 0≤ i ∧ 0≤j ∧ 0≤l ∧ Separates (i,j,l) ∧ pitch (i,j,l)=2*t

theorem half_limit (u : 0<t) (e : Available t) : t=10 ∨ 13≤t := by
  obtain ⟨a,b,c,p,y⟩ := e
  have g := by_parity p (by omega)
  by_contra! h
  have n : NoStep t.toNat := by
    rcases (show t.toNat=11 ∨ t.toNat=12 by omega) with r|r
    · rw [r]; exact no_step11
    rw [r]; exact no_step12
  exact avoids p y u n

theorem half_full (h : t=10 ∨ 13≤t) : PositiveMenu t := by
  rcases h with rfl|h
  · exact ⟨1,1,6,by decide,by decide,by decide,fast,by decide⟩
  rcases (show t=13 ∨ t=14 ∨ t=15 ∨ 16≤t by omega) with rfl|rfl|rfl|u
  · exact ⟨1,6,4,by decide,by decide,by decide,sound (by decide +kernel),by decide⟩
  · exact ⟨1,7,4,by decide,by decide,by decide,sound (by decide +kernel),by decide⟩
  · exact ⟨1,4,8,by decide,by decide,by decide,sound (by decide +kernel),by decide⟩
  refine ⟨1,1,t-4,by decide,by decide,by omega,long_step u,?_⟩
  simp only [pitch,dot]
  omega

theorem PositiveMenu.forget (h : PositiveMenu t) : Available t := by
  obtain ⟨i,j,l,_,_,_,p,y⟩ := h
  exact ⟨i,j,l,p,y⟩

theorem positive_menu : PositiveMenu t ↔ t=10 ∨ 13≤t := by
  refine ⟨fun p => half_limit ?_ p.forget,half_full⟩
  obtain ⟨i,j,l,x,y,z,h,e⟩ := p
  have := (complete h).1
  simp only [pitch,dot] at e this
  omega

theorem Available.turn (h : Available t) : Available (-t) := by
  obtain ⟨i,j,l,p,y⟩ := h
  refine ⟨-i,-j,-l,reverse_scale p,?_⟩
  simp only [pitch,dot,neg_mul] at y ⊢
  omega

theorem all_increments : Available t ↔ |t|=10 ∨ 13≤|t| := by
  constructor
  · intro w
    rcases lt_trichotomy t 0 with n|e|p
    · rw [abs_of_neg n]
      exact half_limit (by omega) w.turn
    · obtain ⟨a,b,c,p,y⟩ := w
      have := (complete p).1
      omega
    rw [abs_of_pos p]
    exact half_limit p w
  intro q
  have g := (half_full q).forget
  rcases le_total 0 t with n|n
  · rwa [abs_of_nonneg n] at g
  rw [abs_of_nonpos n] at g
  simpa using g.turn

theorem increments_exact (p : ℤ) :
    (∃ s : Scale, Separates s ∧ pitch s=p) ↔ p%2=0 ∧ (|p|=20 ∨ 26≤|p|) := by
  constructor
  · rintro ⟨⟨a,b,c⟩,h,e⟩
    have d : pitch (a,b,c)=2*(3*a+b+c) := by simp only [pitch,dot]; omega
    have u := all_increments.mp (show Available (3*a+b+c) from ⟨a,b,c,h,d⟩)
    rw [← e,d,abs_mul,show |(2:ℤ)|=2 by decide]
    omega
  rintro ⟨x,y⟩
  have g : 2*(p/2)=p := by omega
  have u : |p|=2*|p/2| := by
    calc
      _ = |2*(p/2)| := congrArg _ g.symm
      _ = _ := by rw [abs_mul,show |(2:ℤ)|=2 by decide]
  obtain ⟨a,b,c,w,e⟩ := (all_increments (t:=p/2)).mpr (by omega)
  exact ⟨(a,b,c),w,e.trans g⟩

end Shores.Grading

end Hex.Honey
