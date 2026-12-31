import LarkMatrix

/-! A one-pass check for distinct values. The modulus can be arbitrary. Only a successful test is used in the proof. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle

def vacant : List ℕ → ℕ → Bool
  | [], _ => true
  | n::l, b => (!b.testBit n) && vacant l (b ||| (2^n))

theorem vacant_sound {L : List ℕ} {b : ℕ} (h : vacant L b=true) :
    L.Nodup ∧ ∀ n ∈ L, b.testBit n=false := by
  induction L generalizing b with
  | nil => simp
  | cons x L ih =>
    rw [vacant,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨a,q⟩ := ih h.2
    rw [List.nodup_cons]
    refine ⟨⟨?_,a⟩,?_⟩
    · intro m
      have p := q x m
      simp [Nat.testBit_or] at p
    intro n i
    rcases List.mem_cons.mp i with rfl|i
    · exact h.1
    have p := q n i
    rw [Nat.testBit_or,Bool.or_eq_false_iff] at p
    exact p.1

def slots (L : List Panel) (m : ℕ) : List ℕ :=
  (L.map line).map fun n => (n % (m:ℤ)).toNat

theorem checked_keys {L : List Panel} (m : ℕ) (h : vacant (slots L m) 0=true) :
    (L.map line).Nodup :=
  (vacant_sound h).1.of_map _

theorem checked_ids {L : List Panel} (h : vacant (L.map Panel.ix) 0=true) :
    (L.map Panel.ix).Nodup := (vacant_sound h).1

end Grow.Saddle
end Hex.Honey
