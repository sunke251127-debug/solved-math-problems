import Patterns.SpaceEntry

/-!
# A bounded scan with early exit at the first obstruction

Each search runs from small to large indices. A positive answer may
stop the scan well before the conservative pattern bound. In the
negative case the number of comparisons is finite but can be large.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Axis Set

variable {P K J : ℕ}

def seek (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => false
  | a, n+1 => if f a then true else seek f (a+1) n

def bit (f : Bool → Bool) := f false || f true

theorem seek_iff (f : ℕ → Bool) (a n : ℕ) :
    seek f a n = true ↔ ∃ i, a ≤ i ∧ i < a+n ∧ f i = true := by
  induction n generalizing a with
  | zero =>
    simp only [seek,Nat.add_zero]
    exact ⟨by intro h; cases h,fun ⟨_,hi,hj,_⟩ => (hj.not_ge hi).elim⟩
  | succ n ih =>
    rw [seek]
    split
    · rename_i h
      exact iff_of_true rfl ⟨a,le_rfl,by omega,h⟩
    rename_i h
    rw [ih]
    refine ⟨fun ⟨i,ha,hb,he⟩ => ⟨i,by omega,by omega,he⟩,?_⟩
    rintro ⟨i,hi,hj,he⟩
    have ha : a ≠ i := fun e => h (e.symm ▸ he)
    exact ⟨i,by omega,by omega,he⟩

theorem bit_iff (f : Bool → Bool) : bit f = true ↔ ∃ b, f b = true := by
  rw [bit,Bool.or_eq_true]
  exact ⟨fun h => h.elim (fun he => ⟨false,he⟩) (fun he => ⟨true,he⟩),
    fun ⟨b,he⟩ => by cases b; exact .inl he; exact .inr he⟩

def scan (P K J : ℕ) : Bool :=
  seek (fun p => seek (fun k => bit fun b => bit fun u =>
    seek (entry P K b u p k) 0 k) K (J+1-K))
    (max P 5) (Uniform.bound P K J - max P 5)

theorem scan_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) :
    scan P K J = true ↔ (exactSet P K J).Nonempty := by
  simp only [scan,seek_iff,bit_iff]
  constructor
  · rintro ⟨p,hl,hu,k,hk₁,hk₂,b,u,i,_,_,he⟩
    obtain ⟨c,hc⟩ := entry_sound hp hk (by omega : k ≤ J) he
    exact ⟨c,(exact_iff hp hk hj).mpr hc⟩
  rintro ⟨c,he⟩
  have hc := he.1.1.1
  have hw : 5 ≤ c.p := by
    obtain ⟨_,_,ht,_⟩ := he.1.2
    exact ht.wide
  have hu := he.1.1.2.2.2.1
  have hi := he.1.1.2.1
  obtain ⟨i,hl,ht⟩ := entry_complete hp hk hc he.1.2 he.2
  exact ⟨c.p,max_le hc.1 hw,by omega,c.k,hc.2,by omega,c.base,c.start,i,Nat.zero_le _,by omega,ht⟩

end Patterns.Weighted.Space
