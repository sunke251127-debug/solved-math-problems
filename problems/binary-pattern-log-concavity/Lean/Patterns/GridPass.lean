import Patterns.GridMinors

/-! It suffices to check the upper triangle of the endpoint pairs.
All computations reduce to the kernel's integer arithmetic. -/

noncomputable section
namespace Patterns.Grid
open Finset Conv.Differences

abbrev Minor := Corner → Corner → ℕ → ℕ → ℤ

def allStrips (h d : ℕ) (F : ℕ → ℕ → ℤ) :=
  (List.range (h+1)).all fun q =>
    (List.range (count h q)).all fun s => check h d F q s

def pairs (h d : ℕ) (M : Minor) : List Corner → Bool
  | [] => true
  | u::us => ((u::us).all fun v => allStrips h d (M u v)) && pairs h d M us

def Good (M : Minor) (us : List Corner) :=
  ∀ u ∈ us, ∀ v ∈ us, ∀ p t, 3 ≤ p → 1 ≤ t → 0 ≤ M u v p t

theorem pairs_good {h d : ℕ} {M : Minor} {us : List Corner}
    (hs : ∀ u v p t, M u v p t=M v u p t)
    (hd : ∀ u v, Chartwise h d (M u v)) (ok : pairs h d M us=true) :
    Good M us := by
  induction us with
  | nil => simp [Good]
  | cons u us ih =>
    rw [pairs,Bool.and_eq_true,List.all_eq_true] at ok
    have he (v : Corner) (hv : v ∈ u::us) (p t : ℕ) (hp : 3 ≤ p) (ht : 1 ≤ t) :
        0 ≤ M u v p t := by
      have hh := ok.1 v hv
      simp only [allStrips,List.all_eq_true,List.mem_range] at hh
      exact (hd u v).nonneg (fun q hq => hh q (by omega)) hp ht
    intro a ha b hb p t hp ht
    rcases List.mem_cons.mp ha with rfl|ha'
    · exact he b hb p t hp ht
    rcases List.mem_cons.mp hb with rfl|hb'
    · rw [hs]; exact he a (List.mem_cons_of_mem _ ha') p t hp ht
    exact ih ok.2 a ha' b hb' p t hp ht

theorem turn_good {h l : ℕ} {us : List Corner} (hh : 2 ≤ h)
    (ok : pairs h (2*(l+h-1)) (turn h l) us=true) :
    Good (turn h l) us := by
  apply pairs_good _ (turn_degree hh l) ok
  intro u v p t
  unfold turn
  ring

theorem tilt_good {h l : ℕ} {a : ℤ} {us : List Corner} (hh : 2 ≤ h)
    (ok : pairs h (2*(l+h)) (tilt h l a) us=true) :
    Good (tilt h l a) us := by
  apply pairs_good _ (tilt_degree hh l a) ok
  intro u v p t
  unfold tilt
  ring

def two (e k : ℤ) : List Corner := [⟨e,0,0,0⟩,⟨e,k,0,0⟩]

def threePlain := two 0 4
def threeEdge : List Corner := [⟨1,0,0,0⟩,⟨1,4,0,0⟩,⟨1,4,4,0⟩]
def fourPlain : List Corner := [⟨0,0,0,0⟩,⟨0,4,0,0⟩,⟨0,8,0,16⟩]
def fourEdge : List Corner := [⟨1,0,0,0⟩,⟨1,4,0,0⟩,⟨1,4,4,0⟩,⟨1,8,4,16⟩]

end Patterns.Grid
