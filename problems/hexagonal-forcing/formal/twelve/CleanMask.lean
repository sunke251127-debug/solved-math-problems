import TightMask

/-! A single pass over each arm computes its occupied bits and rejects repeated cells. The proof uses only the forward implication for that test. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}


def freshPaint : List Pt → ℕ × Bool
  | [] => (0,true)
  | p::t =>
    let z := freshPaint t
    ((2^field p) ||| z.1, (!z.1.testBit (field p)) && z.2)

theorem fresh_eq (D : List Pt) : (freshPaint D).1=paint D := by
  induction D with
  | nil => rfl
  | cons p D ih => simp only [freshPaint,paint,ih]

theorem bit_on (m : p ∈ D) : (paint D).testBit (field p)=true := by
  induction D with
  | nil => contradiction
  | cons q D ih =>
    rw [paint,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp m with rfl|i
    · exact .inl Nat.testBit_two_pow_self
    exact .inr (ih i)

theorem fresh_only (u : (freshPaint D).2=true) : D.Nodup := by
  induction D with
  | nil => exact List.nodup_nil
  | cons q D ih =>
    simp only [freshPaint,fresh_eq,Bool.and_eq_true,Bool.not_eq_true'] at u
    exact List.nodup_cons.mpr ⟨fun m => Bool.false_ne_true (u.1.symm.trans (bit_on m)),ih u.2⟩

theorem light_halo (m : p ∈ D) (u : q=p ∨ Adj p q) :
    (paint (D.flatMap stencil)).testBit (field q)=true := by
  apply bit_on
  apply List.mem_flatMap.mpr
  refine ⟨_,m,?_⟩
  rcases u with rfl|⟨i,rfl⟩
  · exact List.mem_cons_self ..
  fin_cases i <;> simp [stencil]

theorem paint_ok (a : x.marks=paint x.cells) (b : x.halo=paint (x.cells.flatMap stencil)) :
    x.ok := by
  intro p i
  rw [a,b]
  exact ⟨bit_on i,light_halo i (.inl rfl),fun j => light_halo i (.inr ⟨j,rfl⟩)⟩

theorem mask_space (h : (paint D &&& x.halo)=0) (m : x.ok) :
    ∀ p ∈ D, ∀ q ∈ x.cells, ¬(p=q ∨ Adj p q) := by
  intro p i q j v
  have l : x.halo.testBit (field p)=true := by
    rcases v with rfl|v
    · exact (m _ j).2.1
    obtain ⟨s,w⟩ := v.symm
    exact w ▸ (m q j).2.2 s
  have k := congrArg (fun t : ℕ => t.testBit (field p)) h
  simp only [Nat.testBit_and,bit_on i,l,Bool.and_true,Nat.zero_testBit] at k
  contradiction

end Saddle
end Grow
end Hex.Honey
