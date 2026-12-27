import Coded

/-! Palindromes and reverse-complement palindromes. Peeling off
both end symbols gives the same two-step count in either case. -/
namespace Hex.Honey.Charge
open Finset

def binary : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => ((univ : Finset Bool) ×ˢ binary n).image fun p => p.1::p.2

def pal (b : Bool) (n : ℕ) := (binary n).filter fun L => reflectWord b L=L

variable {b : Bool} {n : ℕ} {L : List Bool}

theorem in_binary : L ∈ binary n ↔ L.length=n := by
  induction n generalizing L with
  | zero => simp [binary]
  | succ n ih => cases L <;> simp [binary,ih]

theorem binary_card (n : ℕ) : (binary n).card=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have g : Function.Injective fun p : Bool × List Bool => p.1::p.2 := by
      rintro ⟨x,L⟩ ⟨y,K⟩ e
      simpa using e
    rw [binary,card_image_of_injective _ g,card_product,card_univ,Fintype.card_bool,ih,pow_succ,
      mul_comm]

theorem in_pal : L ∈ pal b n ↔ L.length=n ∧ reflectWord b L=L := by
  simp [pal,in_binary]

def frameWord (b : Bool) (p : Bool × List Bool) : List Bool :=
  p.1::(p.2++[toggle b p.1])

theorem frame_flip (b x : Bool) (L : List Bool) :
    reflectWord b (frameWord b (x,L))=frameWord b (x,reflectWord b L) := by
  have t : toggle b (toggle b x)=x := by cases b <;> cases x <;> rfl
  simp [reflectWord,frameWord,t]

theorem frame_inj (b : Bool) : Function.Injective (frameWord b) := by
  rintro ⟨x,L⟩ ⟨y,K⟩ e
  obtain ⟨rfl,m⟩ := List.cons.inj e
  exact Prod.ext rfl (List.append_cancel_right m)

theorem pal_succ (b : Bool) (n : ℕ) : (pal b (n+2)).card=2*(pal b n).card := by
  have f : pal b (n+2)=((univ : Finset Bool) ×ˢ pal b n).image (frameWord b) := by
    ext L
    rw [in_pal,mem_image]
    constructor
    · rintro ⟨l,e⟩
      obtain _|⟨x,K⟩ := L
      · simp at l
      have k : K ≠ [] := by rintro rfl; simp at l
      have u : ∃ A y, K=A++[y] := ⟨_,_,(List.dropLast_append_getLast k).symm⟩
      obtain ⟨A,y,rfl⟩ := u
      have m : toggle b y=x := by
        rw [reflectWord,List.reverse_cons,List.reverse_append,List.reverse_singleton,
          List.cons_append,List.cons_append,List.map_cons] at e
        exact (List.cons.inj e).1
      have q : y=toggle b x := by rw [← m];cases b <;> cases y <;> rfl
      subst y
      change reflectWord b (frameWord b (x,A))=frameWord b (x,A) at e
      rw [frame_flip] at e
      have c := congrArg Prod.snd (frame_inj b e)
      exact ⟨(x,A),mem_product.mpr ⟨mem_univ _,in_pal.mpr ⟨by simp at l;omega,c⟩⟩,rfl⟩
    rintro ⟨⟨x,K⟩,u,rfl⟩
    obtain ⟨l,e⟩ := in_pal.mp (mem_product.mp u).2
    rw [frame_flip,e]
    simp [frameWord,l]
  rw [f,card_image_of_injective _ (frame_inj b),card_product,card_univ,Fintype.card_bool]

theorem pal_total (n : ℕ) :
    (pal false (n+1)).card+(pal true (n+1)).card=2*2^((n+1)/2) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [pal_succ,pal_succ,← mul_add,ih,show (n+2+1)/2=(n+1)/2+1 by omega,pow_succ]
    ring

end Hex.Honey.Charge
