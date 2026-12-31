import TrellisReal

/-! Two disjoint pairs of row differences bound the total multiplicity of any fixed test list. Equality leaves only four positions. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Trellis
open World Shores Shores.Delta Books Books.Sections
variable {D : World} {A B : Finset Pt} {i j : Fin 5} {x y z : ℕ} {X : Multiset ℕ}

variable {d n a b c e : ℕ} {S T : Multiset ℕ}

def hit (i j : Fin 5) (x : ℕ) := if readout i x=readout j x then 0 else 1

def dist (S : Multiset ℕ) (i j : Fin 5) := (S.map (hit i j)).sum

def ApartBy (d : ℕ) (S : Multiset ℕ) := ∀ i j, i≠j → d≤dist S i j

def core : Finset ℕ := {49,62,70,79}

def round (a b c e : ℕ) :=
  Multiset.replicate a 49+Multiset.replicate b 70+
    Multiset.replicate c 62+Multiset.replicate e 79

theorem dist_cons (x : ℕ) (S : Multiset ℕ) (i j : Fin 5) :
    dist (x ::ₘ S) i j=hit i j x+dist S i j := by simp [dist]

theorem disjoint_columns : ∀ x : ℕ,
    hit 0 3 x+hit 0 2 x≤1 ∧ hit 0 3 x+hit 1 4 x≤1 ∧
      (hit 0 3 x+hit 0 2 x=1 → hit 0 3 x+hit 1 4 x=1 → x ∈ core) := by
  have v : ∀ m ∈ insert 0 keys,
      hit 0 3 m+hit 0 2 m≤1 ∧ hit 0 3 m+hit 1 4 m≤1 ∧
        (hit 0 3 m+hit 0 2 m=1 → hit 0 3 m+hit 1 4 m=1 → m ∈ core) := by decide +kernel
  intro x
  have h := v _ (range_cut x)
  have eq : cut x ∈ core ↔ x ∈ core := by
    unfold cut
    split
    · rfl
    next e =>
      have z : core ⊆ keys := by decide +kernel
      exact iff_of_false (by decide) (fun u => e (z u))
  simp only [hit,clipped,eq] at h
  exact h

theorem capacity (S : Multiset ℕ) :
    dist S 0 3+dist S 0 2≤S.card ∧ dist S 0 3+dist S 1 4≤S.card ∧
    (dist S 0 3+dist S 0 2=S.card → dist S 0 3+dist S 1 4=S.card →
      ∀ x ∈ S, x ∈ core) := by
  induction S using Multiset.induction_on with
  | empty => simp [dist]
  | @cons x s ih =>
    obtain ⟨p,q,h⟩ := disjoint_columns x
    obtain ⟨r,t,u⟩ := ih
    simp only [dist_cons,Multiset.card_cons]
    refine ⟨by omega,by omega,fun a b z v => ?_⟩
    rcases Multiset.mem_cons.mp v with e|e
    · subst z
      exact h (by omega) (by omega)
    exact u (by omega) (by omega) _ e

theorem size_bound (v : ApartBy d S) : 2*d≤S.card := by
  have p := v 0 3 (by decide)
  have q := v 0 2 (by decide)
  have := (capacity S).1
  omega

theorem exclusive (v : ApartBy d S) (s : S.card≤2*d) : ∀ x ∈ S, x ∈ core := by
  have p := v 0 3 (by decide)
  have q := v 0 2 (by decide)
  have r := v 1 4 (by decide)
  obtain ⟨a,b,c⟩ := capacity S
  exact c (by omega) (by omega)

end Grow.Saddle.Gauge.Trellis
end Hex.Honey
