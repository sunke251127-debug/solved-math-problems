import SplitCoordinates

/-! Soundness of binary subdivisions, including sharing a boundary in an order split. -/
namespace Screening.Split.Packet

inductive Mode | ordinary | wide | small | exact

inductive Tree
  | tip (m : Mode)
  | shift (i : Ix) (a b : Tree)
  | order (i j : Ix) (strict : Bool) (a b : Tree)

abbrev Test := Env Poly → Mode → Bool

def run (c : Test) : Tree → Bool
  | .tip m => c inputs m
  | .shift i a b =>
      run (fun p => c (plug 0 p i)) a &&
      run (fun p => c (inc 1 p i)) b
  | .order i j strict a b =>
      !(decide (i=j)) &&
      run (fun p => c (bump 0 p j i)) a &&
      run (fun p => c (bump (number strict.toNat) p i j)) b

def Valid (c : Test) (G : Env ℕ → Prop) :=
  ∀ {p P x m}, Link p P x → c P m = true → G x

theorem sound {c : Test} {G : Env ℕ → Prop} (v : Valid c G)
    (d : Tree) (ok : run c d = true) (x : Env ℕ) : G x := by
  induction d generalizing c G x with
  | tip m => exact v (linked x) ok
  | shift i a b l r =>
    simp only [run,Bool.and_eq_true] at ok
    by_cases h : x i = 0
    · have g := l (G:=fun y => G (plug 0 y i))
        (fun e t => v (e.plugged i) t) ok.1 (omitAt 0 x i)
      simpa only [plug_back h] using g
    have g := r (G:=fun y => G (inc 1 y i))
      (fun e t => v (e.increased i) t) ok.2 (put x i (x i-1))
    simpa only [inc_back h] using g
  | order i j strict a b l r =>
    simp only [run,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at ok
    have ne : i ≠ j := ok.1.1
    by_cases h : x i ≤ x j
    · have g := l (G:=fun y => G (bump 0 y j i))
        (fun e t => v (e.bumped j i 0) t) ok.1.2 (put x j (x j-(x i+0)))
      simpa only [bump_back (s:=0) (Ne.symm ne) h] using g
    have h' : x j + strict.toNat ≤ x i := by cases strict <;> simp <;> omega
    have g := r (G:=fun y => G (bump strict.toNat y i j))
        (fun e t => v (e.bumped i j strict.toNat) t) ok.2
        (put x i (x i-(x j+strict.toNat)))
    simpa only [bump_back ne h'] using g

end Screening.Split.Packet
