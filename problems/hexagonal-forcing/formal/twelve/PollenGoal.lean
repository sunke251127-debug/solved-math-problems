import PollenInduction

/-! A lower bound for every height, including an unrestricted plan. Bounds for the first question use a single unit of slack at the initial state. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Pollen
open Plan
variable {a : Survey} {i j k v n d m s h e u q : ℕ} {f : ℕ → Plan} {S : Finset ℕ} {t : Plan}
variable {p : Scale} {C : List Column} {z : Column}
variable {B : Ledger} {w : Price}

variable {L : List ℕ} {x y z : ℕ}

def Answers (p : Scale) (L : List ℕ) (t : Plan) :=
  ∀ ⦃A : Finset Pt⦄ ⦃i⦄, i ∈ cases32 → Exhibits A (sheet (i+1)) →
    (t.run (readout L A)).1=p.label i

theorem answers_iff :
    Answers p L t ↔ Classifies p t (series L) cases32 := by
  refine ⟨fun w i g => ?_,fun w A i g b => ?_⟩
  · obtain ⟨_,_,a⟩ := realized g
    rw [← on_shape a g]
    exact w g a
  rw [on_shape b g]
  exact w i g

def Wall (L : List ℕ) (t : Plan) (h : ℕ) :=
  ∀ A, Optimal A 10 → (t.run (readout L A)).2≤h

def bill (p : Scale) (L : List ℕ) (t : Plan) := paid p t (series L) cases32

def quote (d x y z h : ℕ) := if h≤d then x else if h≤d+1 then y else z

def Limit (p : Scale) (L : List ℕ) (d x y z : ℕ) :=
  ∀ t h, Answers p L t → Wall L t h →
    d≤h ∧ quote d x y z h≤bill p L t ∧
      (h=d → ∃ m ∈ p.starts, t.first=some m) ∧
      (bill p L t=quote d x y z h → t.first=some p.best)

theorem tied {a c : ℕ} (u : a+(if m≠p.best then 1 else 0)≤c) :
    a≤c ∧ (c=a → m=p.best) := by
  split at u <;> omega

theorem Trust.limit (v : Desks (series L) C) (r : Trust p B C)
    (s : B 0=⟨4294967295,d,z,x,y⟩) (l : 1≤d) : Limit p L d x y z := by
  intro t h c b
  have j := answers_iff.mp c
  have k := time_iff.mpr b
  have e : active (B 0).bits=cases32 := by rw [s];exact universe_active
  rw [← e] at j k
  cases t with
  | finish i =>
    have n := (r.lower v (finish i) (i:=0) (h:=0) (by decide) j (by intro a _;exact Nat.le_refl 0)).1
    rw [s] at n
    change d≤0 at n
    omega
  | ask m f =>
    have g := ask_bound v r (fun i => r.lower v (f i)) (i:=0) (by decide) j k
    rw [e,s] at g
    simp only [Price.First,Price.delay,Price.fee,true_and] at g
    obtain ⟨w,r₁,r₂,r₃⟩ := g
    have o : quote d x y z h+(if m≠p.best then 1 else 0) ≤ bill p L (ask m f) := by
      unfold quote
      split
      next a => exact r₂ a
      split
      next a => exact r₃ a
      exact r₁
    have a := tied o
    refine ⟨by omega,a.1,fun l => ?_,fun g => congrArg some (a.2 g)⟩
    by_cases z : m ∈ p.starts
    · exact ⟨m,z,rfl⟩
    simp [z] at w
    omega

end Books.Sections.Policy.Pollen
end Hex.Honey
