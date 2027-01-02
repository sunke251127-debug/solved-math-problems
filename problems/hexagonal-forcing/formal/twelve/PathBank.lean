import PathBell

/-! A certificate is a table of numerical lower bounds, with interval checks covering every possible address. Pointer values are untrusted. Each mask and both Bellman inequalities are checked. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Books.Sections.Policy
open World
variable {i j v n d m s : ℕ}

def unpack (x : ℕ) : Entry :=
  ⟨x%4294967296,(x >>> 32)%16,(x >>> 36)%1024⟩

def lookup (blocks : ℕ → ℕ) : Board :=
  fun i => unpack ((blocks (i/64)) >>> (46*(i%64)))

variable {B : Board} {C : List Column} {L : List ℕ} {j k r : ℕ}

def Interval (B : Board) (C : List Column) (L : List ℕ) (i j : ℕ) :=
  ∀ u : ℕ, i≤u → u<j → ∃ x, SoundAt B C L u x

def approve (B : Board) (C : List Column) (L : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, h::s => decide (SoundAt B C L i h) && approve B C L (i+1) s

theorem from_code (i : ℕ) (h : List ℕ) (v : approve B C L i h=true) :
    Interval B C L i (i+h.length) := by
  induction h generalizing i with
  | nil => intro u m e; simp at e; omega
  | cons x xs ih =>
    intro u m e
    rw [approve,Bool.and_eq_true,decide_eq_true_eq] at v
    by_cases g : i=u
    · subst u
      exact ⟨x,v.1⟩
    rw [List.length_cons] at e
    exact ih _ v.2 u (by omega) (by omega)

theorem Interval.next (a : Interval B C L i j) (b : Interval B C L j k) :
    Interval B C L i k := by
  intro t m p
  by_cases e : t<j
  · exact a t m e
  exact b t (by omega) p

theorem Interval.certify (a : Interval B C L 0 2048) : Certificate B C L :=
  fun i u => a i (Nat.zero_le _) u

end Books.Sections.Policy

end Hex.Honey
