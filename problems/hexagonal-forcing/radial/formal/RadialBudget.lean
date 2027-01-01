import RadialWeights

/-! Normalize the four arms. The diagonal domains describe the cases where the two triples are identical. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open Shores.Annual
variable {a b c d j n w m i k : ℕ} {L Q : List ℕ}
variable {u v : ℕ}

abbrev Key := ℕ × ℕ
abbrev DuoKey := Key × Key

def square (n : ℕ) := range (n+1) ×ˢ range (n+1)
def fourth (n : ℕ) := square n ×ˢ square n

def small (n : ℕ) := (fourth n).filter fun s => 3+s.1.1+s.1.2+s.2.1+s.2.2=n
def large (n : ℕ) := (fourth n).filter fun s => 4+2*s.1.1+2*s.2.1+s.1.2+s.2.2≤n
def fixedSmall (n : ℕ) := (square n).filter fun s => 3+2*s.1+2*s.2=n
def fixedLarge (n : ℕ) := (square n).filter fun s => 4+4*s.1+2*s.2≤n

theorem small_mem : ((a,b),(c,d)) ∈ small n ↔ 3+a+b+c+d=n := by
  simp [small,fourth,square]
  omega

theorem large_mem : ((a,b),(c,d)) ∈ large n ↔ 4+2*a+2*c+b+d≤n := by
  simp [large,fourth,square]
  omega

theorem fixedSmall_mem : (a,b) ∈ fixedSmall n ↔ 3+2*a+2*b=n := by
  simp [fixedSmall,square]
  omega

theorem fixedLarge_mem : (a,b) ∈ fixedLarge n ↔ 4+4*a+2*b≤n := by
  simp [fixedLarge,square]
  omega

def twinKey (s : Key) : DuoKey := (s,s)

theorem diagonal_small (n : ℕ) :
    ((small n).filter fun x => x.swap=x).card=(fixedSmall n).card := by
  have e : ((small n).filter fun x => x.swap=x)=(fixedSmall n).image twinKey := by
    ext ⟨⟨a,b⟩,⟨c,d⟩⟩
    rw [mem_filter,small_mem,mem_image]
    constructor
    · rintro ⟨h,p⟩
      change ((c,d),(a,b))=((a,b),(c,d)) at p
      cases Prod.mk.inj p |>.1
      exact ⟨(a,b),fixedSmall_mem.mpr (by omega),rfl⟩
    rintro ⟨⟨i,j⟩,p,e⟩
    rw [fixedSmall_mem] at p
    unfold twinKey at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ := e
    exact ⟨by omega,rfl⟩
  rw [e,card_image_of_injective _ (show Function.Injective twinKey from
    fun _ _ h => congrArg Prod.fst h)]

theorem diagonal_large (n : ℕ) :
    ((large n).filter fun x => x.swap=x).card=(fixedLarge n).card := by
  have e : ((large n).filter fun x => x.swap=x)=(fixedLarge n).image twinKey := by
    ext ⟨⟨a,b⟩,⟨c,d⟩⟩
    rw [mem_filter,large_mem,mem_image]
    constructor
    · rintro ⟨h,p⟩
      change ((c,d),(a,b))=((a,b),(c,d)) at p
      cases Prod.mk.inj p |>.1
      exact ⟨(a,b),fixedLarge_mem.mpr (by omega),rfl⟩
    rintro ⟨⟨i,j⟩,p,e⟩
    rw [fixedLarge_mem] at p
    unfold twinKey at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ := e
    exact ⟨by omega,rfl⟩
  rw [e,card_image_of_injective _ (show Function.Injective twinKey from
    fun _ _ h => congrArg Prod.fst h)]

end Radial
end Hex.Honey
