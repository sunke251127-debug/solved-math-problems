import Oriented
import CutPair
import MotionRule

/-! Glue patches with prescribed matrices. The coupled operation
flips polarity once and restores it at the second outlet. -/
namespace Hex.Honey.Charge
open Finset Mode
set_option autoImplicit false
set_option maxHeartbeats 1400000

abbrev LinkForm := ∀ {R : Type} [CommSemiring R], R → Mode → Mode → R
abbrev EndForm := ∀ {R : Type} [CommSemiring R], R → Mode → R

def RealStep (a b : Bool) (h : ℕ) (U : LinkForm) :=
  ∃ P : Patch, ∃ o : Pt, Disk P.C h ∧ Perfect P ∧ 0<o.1 ∧
    lineStart P.C 0 ∧ lineEnd P.C o ∧ P.M 0 0 ∧ P.M o o ∧
    ∃ (α : Type) (S : Finset α) (f : α → State) (v : α → BlockRow),
      Biport a b P 0 o S f v ∧ ∀ {R : Type} [CommSemiring R] (z : R) (i j : Mode),
        channel S v i j z=U z i j

def RealEnd (a : Bool) (h : ℕ) (F : EndForm) :=
  ∃ P : Patch, Pending P h ∧ ∃ (α : Type) (S : Finset α) (f : α → State) (v : α → EndRow),
    Oriented a P 0 S f v ∧ ∀ {R : Type} [CommSemiring R] (z : R) (j : Mode),
      subtotal S v j z=F z j

def bridgeForm : LinkForm := fun z => connector z
def letterForm (d : ℕ) : LinkForm := fun z => panel d z
def nextEnd (F : EndForm) (U : LinkForm) : EndForm :=
  fun z => contract (F z) (U z)

variable {F : EndForm} {U : LinkForm} {a b : Bool} {h g n r d k : ℕ} {W : List ℕ}

theorem RealEnd.next (w : RealEnd a h F) (y : RealStep a b g U) :
    RealEnd b (h+g) (nextEnd F U) := by
  obtain ⟨P,l,α,S,f,v,c,j⟩ := w
  obtain ⟨Q,o,s,q,o0,z,x,i,u,β,T,e,t,m,y⟩ := y
  refine ⟨_,l.add s q o0 z x i u,_,_,_,_,
    (c.join m l.pm q ⟨l.endAt,z,l.paired,i⟩ u).at_origin,?_⟩
  intro R _ z a
  rw [feed,j,j,j,y,y,y]
  rfl

def arrive (r : ℕ) (W : List ℕ) : EndForm :=
  fun z => openAt (2+r+4*W.length+W.sum) (journey z (seed r z) W) z

def stockArea (r : ℕ) (W : List ℕ) := 22+35*W.length+9*(r+W.sum)
def readyFor (r : ℕ) (W : List ℕ) := RealEnd false (stockArea r W) (arrive r W)

theorem ready_seed (b : r<4) : readyFor r [] := by
  obtain ⟨l,α,S,f,v,c,j⟩ := straight_start b
  refine ⟨straight r 0,?_,α,S,f,v,c.orient,?_⟩
  · rw [show stockArea r []=22+9*r by simp [stockArea]]
    exact ⟨l.disk,l.perfect,l.paired,l.last⟩
  exact fun z o => j z o

theorem ready_extend (w : readyFor r W) (p : RealStep false true 13 bridgeForm)
    (q : RealStep true false (22+9*d) (letterForm d)) : readyFor r (W++[d]) := by
  have b := (RealEnd.next w p).next q
  have e : @nextEnd (@nextEnd (arrive r W) bridgeForm) (letterForm d)= @arrive r (W++[d]) := by
    funext R _ z o
    simp only [nextEnd,arrive,bridgeForm,letterForm,contract_pair,journey_append,
      List.length_append,List.sum_append,List.length_cons,List.length_nil,List.sum_cons,
      List.sum_nil,journey]
    rw [show 2+r+4*W.length+W.sum+4+d=2+r+4*(W.length+(0+1))+(W.sum+(d+0)) by omega]
  rw [e,show stockArea r W+13+(22+9*d)=stockArea r (W++[d]) by
    simp only [stockArea,List.length_append,List.length_cons,List.length_nil,List.sum_append,
      List.sum_cons,List.sum_nil];omega] at b
  exact b

end Hex.Honey.Charge
