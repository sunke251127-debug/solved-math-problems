import PollenInduction

/-! The data file stores a 32-bit mask, a four-bit height and three 24-bit lower bounds. It need not be trusted. -/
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

def extract (x : ℕ) : Price :=
  ⟨x%4294967296,(x >>> 32)%16,(x >>> 36)%16777216,(x >>> 60)%16777216,(x >>> 84)%16777216⟩

def access (blocks : ℕ → ℕ) : Ledger :=
  fun i => extract ((blocks (i/32)) >>> (108*(i%32)))

def Interval (p : Scale) (B : Ledger) (C : List Column) (i j : ℕ) :=
  ∀ u : ℕ, i≤u → u<j → ∃ x, Verified p B C u x

def approve (p : Scale) (B : Ledger) (C : List Column) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, h::s => decide (Verified p B C i h) && approve p B C (i+1) s

theorem from_code (i : ℕ) (h : List ℕ) (v : approve p B C i h=true) :
    Interval p B C i (i+h.length) := by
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

theorem Interval.next (a : Interval p B C i j) (b : Interval p B C j k) :
    Interval p B C i k := by
  intro t m p
  by_cases e : t<j
  · exact a t m e
  exact b t (by omega) p

theorem Interval.certify (a : Interval p B C 0 2048) : Trust p B C :=
  fun i u => a i (Nat.zero_le _) u

end Books.Sections.Policy.Pollen
end Hex.Honey
