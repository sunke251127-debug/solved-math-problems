import RadialBudget
import CinderSteps

/-! Biject the two ordered-pair domains, their fixed parts and the two excess corrections with the six vector counts. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open Shores.Annual
variable {a b c d j n w m i k : ℕ} {L Q : List ℕ}

def encodeA : DuoKey → List ℕ
  | ((a,b),(c,d)) => [a,b,c,d]

theorem packingA (n : ℕ) : ((small n).card : ℤ) = ways 3 [1,1,1,1] n := by
  have h : Function.Injective encodeA := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨x,y⟩,⟨z,w⟩⟩ e
    simp [encodeA] at e ⊢
    omega
  rw [← vector_count,← card_image_of_injective _ h]
  suffices (small n).image encodeA=vectors 3 [1,1,1,1] n by rw [this]
  ext L
  rw [mem_image]
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,p,rfl⟩
    rw [small_mem] at p
    rw [encodeA,weightA]
    omega
  intro q
  obtain ⟨a,b,c,d,rfl,z0⟩ := parseA q
  refine ⟨((a,b),(c,d)), by rw [small_mem];omega,?_⟩
  rfl

def encodeB : Key → List ℕ
  | (a,b) => [a,b]

theorem packingB (n : ℕ) : ((fixedSmall n).card : ℤ) = ways 3 [2,2] n := by
  have h : Function.Injective encodeB := by
    rintro ⟨a,b⟩ ⟨x,y⟩ e
    simp [encodeB] at e ⊢
    omega
  rw [← vector_count,← card_image_of_injective _ h]
  suffices (fixedSmall n).image encodeB=vectors 3 [2,2] n by rw [this]
  ext L
  rw [mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,p,rfl⟩
    rw [fixedSmall_mem] at p
    rw [encodeB,weightB]
    omega
  intro q
  obtain ⟨a,b,rfl,z0⟩ := parseB q
  refine ⟨(a,b), by rw [fixedSmall_mem];omega,?_⟩
  rfl

def encodeC (n : ℕ) : DuoKey → List ℕ
  | ((a,c),(b,d)) => [a,b,c,d,n-(4+2*a+2*b+1*c+1*d)]

theorem packingC (n : ℕ) : ((large n).card : ℤ) = ways 4 [2,2,1,1,1] n := by
  have h : Function.Injective (encodeC n) := by
    rintro ⟨⟨a,c⟩,⟨b,d⟩⟩ ⟨⟨x,z⟩,⟨y,w⟩⟩ e
    simp [encodeC] at e ⊢
    omega
  rw [← vector_count,← card_image_of_injective _ h]
  suffices (large n).image (encodeC n)=vectors 4 [2,2,1,1,1] n by rw [this]
  ext L
  rw [mem_image]
  constructor
  · rintro ⟨⟨⟨a,c⟩,⟨b,d⟩⟩,p,rfl⟩
    rw [large_mem] at p
    rw [encodeC,weightC]
    omega
  intro q
  obtain ⟨a,b,c,d,k,rfl,z0⟩ := parseC q
  refine ⟨((a,c),(b,d)), by rw [large_mem];omega,?_⟩
  simp [encodeC]
  omega

def encodeD (n : ℕ) : Key → List ℕ
  | (a,b) => [a,b,n-(4+4*a+2*b)]

theorem packingD (n : ℕ) : ((fixedLarge n).card : ℤ) = ways 4 [4,2,1] n := by
  have h : Function.Injective (encodeD n) := by
    rintro ⟨a,b⟩ ⟨x,y⟩ e
    simp [encodeD] at e ⊢
    omega
  rw [← vector_count,← card_image_of_injective _ h]
  suffices (fixedLarge n).image (encodeD n)=vectors 4 [4,2,1] n by rw [this]
  ext L
  rw [mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,p,rfl⟩
    rw [fixedLarge_mem] at p
    rw [encodeD,weightD]
    omega
  intro q
  obtain ⟨a,b,k,rfl,z0⟩ := parseD q
  refine ⟨(a,b), by rw [fixedLarge_mem];omega,?_⟩
  simp [encodeD]
  omega

def encodeE (n : ℕ) : Shores.Five.TrioKey → List ℕ
  | (a,b,c) => [a,b,c,n-(7+5*a+3*b+2*c)]

theorem packingE (n : ℕ) : ((Shores.Five.box n 7 5 3 2).card : ℤ) = ways 7 [5,3,2,1] n := by
  have h : Function.Injective (encodeE n) := by
    rintro ⟨a,b,c⟩ ⟨x,y,z⟩ e
    simp [encodeE] at e ⊢
    omega
  rw [← vector_count,← card_image_of_injective _ h]
  suffices (Shores.Five.box n 7 5 3 2).image (encodeE n)=vectors 7 [5,3,2,1] n by rw [this]
  ext L
  rw [mem_image]
  constructor
  · rintro ⟨⟨a,b,c⟩,p,rfl⟩
    rw [Shores.Five.box_mem] at p
    rw [encodeE,weightE]
    omega
  intro q
  obtain ⟨a,b,c,k,rfl,z0⟩ := parseE q
  refine ⟨(a,b,c), by rw [Shores.Five.box_mem];omega,?_⟩
  simp [encodeE]
  omega

def encodeF (n : ℕ) : Shores.Five.TrioKey → List ℕ
  | (a,b,c) => [a,b,c,n-(9+5*a+4*b+2*c)]

theorem packingF (n : ℕ) : ((Shores.Five.box n 9 5 4 2).card : ℤ) = ways 9 [5,4,2,1] n := by
  have h : Function.Injective (encodeF n) := by
    rintro ⟨a,b,c⟩ ⟨x,y,z⟩ e
    simp [encodeF] at e ⊢
    omega
  rw [← vector_count,← card_image_of_injective _ h]
  suffices (Shores.Five.box n 9 5 4 2).image (encodeF n)=vectors 9 [5,4,2,1] n by rw [this]
  ext L
  rw [mem_image]
  constructor
  · rintro ⟨⟨a,b,c⟩,p,rfl⟩
    rw [Shores.Five.box_mem] at p
    rw [encodeF,weightF]
    omega
  intro q
  obtain ⟨a,b,c,k,rfl,z0⟩ := parseF q
  refine ⟨(a,b,c), by rw [Shores.Five.box_mem];omega,?_⟩
  simp [encodeF]
  omega

end Radial
end Hex.Honey
