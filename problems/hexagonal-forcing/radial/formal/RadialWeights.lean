import RadialWallet

/-! The six coefficients used for the two total counts, as explicit tuples. In three cases the final unit of weight is an unused budget. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open Shores.Annual
variable {a b c d j n w m i k : ℕ} {L Q : List ℕ}

theorem vector_step (p : Q ∈ vectors j (w::L) n) :
    ∃ i R, Q=i::R ∧ R ∈ vectors j L (n-(w-1+1)*i) := by
  cases Q with
  | nil => exact (vzero p).elim
  | cons i q => exact ⟨i,q,rfl,(vcons.mp p).2⟩

theorem weightA (n a b c d : ℕ) :
    [a,b,c,d] ∈ vectors 3 [1,1,1,1] n ↔ 3+a+b+c+d=n := by
  simp [vcons,vnil]
  omega

theorem parseA (p : Q ∈ vectors 3 [1,1,1,1] n) :
    ∃ a b c d, Q=[a,b,c,d] ∧ 3+a+b+c+d=n := by
  obtain ⟨a,Q0,rfl,h0⟩ := vector_step p
  obtain ⟨b,Q1,rfl,h1⟩ := vector_step h0
  obtain ⟨c,Q2,rfl,h2⟩ := vector_step h1
  obtain ⟨d,Q3,rfl,h3⟩ := vector_step h2
  obtain rfl := (vnil.mp h3).1
  exact ⟨a,b,c,d,rfl,(weightA n a b c d).mp p⟩

theorem weightB (n a b : ℕ) :
    [a,b] ∈ vectors 3 [2,2] n ↔ 3+2*a+2*b=n := by
  simp [vcons,vnil]
  omega

theorem parseB (p : Q ∈ vectors 3 [2,2] n) :
    ∃ a b, Q=[a,b] ∧ 3+2*a+2*b=n := by
  obtain ⟨a,Q0,rfl,h0⟩ := vector_step p
  obtain ⟨b,Q1,rfl,h1⟩ := vector_step h0
  obtain rfl := (vnil.mp h1).1
  exact ⟨a,b,rfl,(weightB n a b).mp p⟩

theorem weightC (n a b c d e : ℕ) :
    [a,b,c,d,e] ∈ vectors 4 [2,2,1,1,1] n ↔ 4+2*a+2*b+c+d+e=n := by
  simp [vcons,vnil]
  omega

theorem parseC (p : Q ∈ vectors 4 [2,2,1,1,1] n) :
    ∃ a b c d e, Q=[a,b,c,d,e] ∧ 4+2*a+2*b+c+d+e=n := by
  obtain ⟨a,Q0,rfl,h0⟩ := vector_step p
  obtain ⟨b,Q1,rfl,h1⟩ := vector_step h0
  obtain ⟨c,Q2,rfl,h2⟩ := vector_step h1
  obtain ⟨d,Q3,rfl,h3⟩ := vector_step h2
  obtain ⟨e,Q4,rfl,h4⟩ := vector_step h3
  obtain rfl := (vnil.mp h4).1
  exact ⟨a,b,c,d,e,rfl,(weightC n a b c d e).mp p⟩

theorem weightD (n a b c : ℕ) :
    [a,b,c] ∈ vectors 4 [4,2,1] n ↔ 4+4*a+2*b+c=n := by
  simp [vcons,vnil]
  omega

theorem parseD (p : Q ∈ vectors 4 [4,2,1] n) :
    ∃ a b c, Q=[a,b,c] ∧ 4+4*a+2*b+c=n := by
  obtain ⟨a,Q0,rfl,h0⟩ := vector_step p
  obtain ⟨b,Q1,rfl,h1⟩ := vector_step h0
  obtain ⟨c,Q2,rfl,h2⟩ := vector_step h1
  obtain rfl := (vnil.mp h2).1
  exact ⟨a,b,c,rfl,(weightD n a b c).mp p⟩

theorem weightE (n a b c d : ℕ) :
    [a,b,c,d] ∈ vectors 7 [5,3,2,1] n ↔ 7+5*a+3*b+2*c+d=n := by
  simp [vcons,vnil]
  omega

theorem parseE (p : Q ∈ vectors 7 [5,3,2,1] n) :
    ∃ a b c d, Q=[a,b,c,d] ∧ 7+5*a+3*b+2*c+d=n := by
  obtain ⟨a,Q0,rfl,h0⟩ := vector_step p
  obtain ⟨b,Q1,rfl,h1⟩ := vector_step h0
  obtain ⟨c,Q2,rfl,h2⟩ := vector_step h1
  obtain ⟨d,Q3,rfl,h3⟩ := vector_step h2
  obtain rfl := (vnil.mp h3).1
  exact ⟨a,b,c,d,rfl,(weightE n a b c d).mp p⟩

theorem weightF (n a b c d : ℕ) :
    [a,b,c,d] ∈ vectors 9 [5,4,2,1] n ↔ 9+5*a+4*b+2*c+d=n := by
  simp [vcons,vnil]
  omega

theorem parseF (p : Q ∈ vectors 9 [5,4,2,1] n) :
    ∃ a b c d, Q=[a,b,c,d] ∧ 9+5*a+4*b+2*c+d=n := by
  obtain ⟨a,Q0,rfl,h0⟩ := vector_step p
  obtain ⟨b,Q1,rfl,h1⟩ := vector_step h0
  obtain ⟨c,Q2,rfl,h2⟩ := vector_step h1
  obtain ⟨d,Q3,rfl,h3⟩ := vector_step h2
  obtain rfl := (vnil.mp h3).1
  exact ⟨a,b,c,d,rfl,(weightF n a b c d).mp p⟩

end Radial
end Hex.Honey
