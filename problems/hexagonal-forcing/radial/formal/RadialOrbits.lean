import RadialAtlas
import RadialPacking
import RadialFibers

/-! The two ordered-pair domains have disjoint outputs. Within each domain the sole identification is exchange of the two terminals. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
open Shores.Five Shores.Delta
variable {T Z : Multiset ℕ} {F : Multiset (Multiset ℕ)} {h i j x y z u v w k n : ℕ} {D E : World}
open Shores.Five.Hearth
variable {U V : Multiset ℕ} {q : ℕ}
variable {s r : DuoKey}

def side2 (n : ℕ) (s : Key) := short (cells n) s.1 (s.2+1)
def side4 (n : ℕ) (s : Key) := face (cells n) (s.1+1) (s.1+1+s.2)
def outputPair (f : Key → Multiset ℕ) (s : DuoKey) :
    Multiset (Multiset ℕ) := f s.1 ::ₘ f s.2 ::ₘ 0

def results2 (n : ℕ) := (small n).image (outputPair (side2 n))
def results4 (n : ℕ) := (large n).image (outputPair (side4 n))

theorem pair_congr (f : Key → Multiset ℕ)
    (a : f r.1=f s.1 ↔ r.1=s.1) (b : f r.1=f s.2 ↔ r.1=s.2)
    (c : f r.2=f s.1 ↔ r.2=s.1) (d : f r.2=f s.2 ↔ r.2=s.2) :
    outputPair f r=outputPair f s ↔ r=s ∨ r=s.swap := by
  constructor
  · intro e
    have m : f r.1 ∈ outputPair f s := by rw [← e];exact Multiset.mem_cons_self ..
    simp only [outputPair,Multiset.mem_cons,Multiset.notMem_zero,or_false] at m
    rcases m with h|h
    · have v := a.mp h
      rw [outputPair,outputPair,h] at e
      have y : ({f r.2} : Multiset (Multiset ℕ))={f s.2} :=
        add_left_cancel (a:=({f s.1} : Multiset (Multiset ℕ))) e
      exact Or.inl (Prod.ext v (d.mp (Multiset.singleton_inj.mp y)))
    · have v := b.mp h
      rw [outputPair,outputPair,h,Multiset.cons_swap (f s.1) (f s.2)] at e
      have y : ({f r.2} : Multiset (Multiset ℕ))={f s.1} :=
        add_left_cancel (a:=({f s.2} : Multiset (Multiset ℕ))) e
      exact Or.inr (Prod.ext v (c.mp (Multiset.singleton_inj.mp y)))
  rintro (rfl|rfl)
  · rfl
  exact Multiset.cons_swap _ _ _

theorem side2_inj {a b : Key} (p : a.1+(a.2+1)<n) (r : b.1+(b.2+1)<n) :
    side2 n a=side2 n b ↔ a=b := by
  rw [side2,side2,short_inj p r,Prod.ext_iff]
  omega

theorem side4_inj {a b : Key} (p : a.1+1+(a.1+1+a.2)<n) (r : b.1+1+(b.1+1+b.2)<n) :
    side4 n a=side4 n b ↔ a=b := by
  rw [side4,side4,ordered_face (by omega) (by omega) p r,Prod.ext_iff]
  omega

theorem results_disjoint (n : ℕ) : Disjoint (results2 n) (results4 n) := by
  apply disjoint_left.mpr
  intro y m p
  obtain ⟨a,_,rfl⟩ := mem_image.mp m
  obtain ⟨b,_,e⟩ := mem_image.mp p
  have h : side2 n a.1 ∈ outputPair (side4 n) b := by rw [e];exact Multiset.mem_cons_self ..
  simp only [outputPair,Multiset.mem_cons,Multiset.notMem_zero,or_false] at h
  exact h.elim short_disjoint short_disjoint

theorem results2_card (n : ℕ) :
    2*(results2 n).card=(small n).card+(fixedSmall n).card := by
  rw [← diagonal_small]
  refine mirror_count (S:=small n) (f:=outputPair (side2 n)) Prod.swap ?_ ?_ ?_
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ p
    change ((c,d),(a,b))∈small n
    rw [small_mem] at p ⊢
    omega
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ p ⟨⟨e,g⟩,⟨l,m⟩⟩ h
    rw [small_mem] at p h
    apply pair_congr
    all_goals apply side2_inj <;> dsimp <;> omega
  exact fun _ _ => rfl

theorem results4_card (n : ℕ) :
    2*(results4 n).card=(large n).card+(fixedLarge n).card := by
  rw [← diagonal_large]
  refine mirror_count (S:=large n) (f:=outputPair (side4 n)) Prod.swap ?_ ?_ ?_
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ p
    change ((c,d),(a,b))∈large n
    rw [large_mem] at p ⊢
    omega
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ p ⟨⟨e,g⟩,⟨l,m⟩⟩ h
    rw [large_mem] at p h
    apply pair_congr
    all_goals apply side4_inj <;> dsimp <;> omega
  exact fun _ _ => rfl

end Radial
end Hex.Honey
