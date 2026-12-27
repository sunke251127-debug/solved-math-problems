import Collision

/-! Two smaller summaries of a forcing distribution on the first
four complete lists. -/
namespace Hex.Honey.Grow
open Finset
variable {A B : Finset Pt} {k : ℕ}

noncomputable def massLead (k : ℕ) (A : Finset Pt) :=
  ((maxima A).card,frequency A k)

theorem massLead_of (h : Congruent A B) (k) : massLead k B=massLead k A :=
  Prod.ext h.max_count (h.frequencies _)

def total3 (i : Fin 4) : ℕ := [64,160,44,128].get i

theorem tally3 (i : Fin 4) :
    (maxima (bests3.get i).toFinset).card=total3 i := by
  rcases (show ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 by decide +kernel) i with
    rfl|rfl|rfl|rfl
  · exact best3_0_checked.count
  · exact best3_1_checked.count
  · exact best3_2_checked.count
  · exact best3_3_checked.count

theorem massLead3 (x : Optimal A 3) (y : Optimal B 3)
    (e : massLead 3 A=massLead 3 B) : leadPair 3 A=leadPair 3 B := by
  obtain ⟨i,g,_⟩ := (catalogue3.2.2 _).mp x
  obtain ⟨j,h,_⟩ := (catalogue3.2.2 _).mp y
  rw [massLead_of g,massLead_of h] at e
  have q := congrArg Prod.fst e
  have w : (leadPair 3 (bests3.get i).toFinset).1=(leadPair 3 (bests3.get j).toFinset).1 :=
    congrArg Prod.snd e
  change (maxima (bests3.get i).toFinset).card=(maxima (bests3.get j).toFinset).card at q
  rw [tally3,tally3] at q
  rw [keyed3,keyed3] at w
  rw [lead_of g,lead_of h,keyed3,keyed3]
  exact (show ∀ i j, total3 i=total3 j → (key3 i).1=(key3 j).1 → key3 i=key3 j
    by decide +kernel) i j q w

def total4 (i : Fin 8) : ℕ := [128,208,128,128,580,672,256,280].get i

theorem tally4 (i : Fin 8) :
    (maxima (bests4.get i).toFinset).card=total4 i := by
  rcases (show ∀ i : Fin 8, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 by decide +kernel) i with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact best4_0_checked.count
  · exact best4_1_checked.count
  · exact best4_2_checked.count
  · exact best4_3_checked.count
  · exact best4_4_checked.count
  · exact best4_5_checked.count
  · exact best4_6_checked.count
  · exact best4_7_checked.count

theorem massLead4 (x : Optimal A 4) (y : Optimal B 4)
    (e : massLead 4 A=massLead 4 B) : leadPair 4 A=leadPair 4 B := by
  obtain ⟨i,g,_⟩ := (catalogue4.2.2 _).mp x
  obtain ⟨j,h,_⟩ := (catalogue4.2.2 _).mp y
  rw [massLead_of g,massLead_of h] at e
  have q := congrArg Prod.fst e
  have w : (leadPair 4 (bests4.get i).toFinset).1=(leadPair 4 (bests4.get j).toFinset).1 :=
    congrArg Prod.snd e
  change (maxima (bests4.get i).toFinset).card=(maxima (bests4.get j).toFinset).card at q
  rw [tally4,tally4] at q
  rw [keyed4,keyed4] at w
  rw [lead_of g,lead_of h,keyed4,keyed4]
  exact (show ∀ i j, total4 i=total4 j → (key4 i).1=(key4 j).1 → key4 i=key4 j
    by decide +kernel) i j q w

theorem early_massLead (a : 1 ≤ k) (b : k ≤ 4) (x : Optimal A k) (y : Optimal B k)
    (e : massLead k A=massLead k B) : ∀ j, frequency A j=frequency B j := by
  apply (leading_complete a b x y).mpr
  rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl|rfl
  · exact (lead_of (unique_of_one catalogue1 x y) _).symm
  · exact (lead_of (unique_of_one catalogue2 x y) _).symm
  · exact massLead3 x y e
  exact massLead4 x y e
end Hex.Honey.Grow