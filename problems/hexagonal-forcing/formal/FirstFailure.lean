import Complete5
import Complete7
import FourSamples
import MassLead

/-! When does partial information determine the forcing distribution
of a minimum-size system? Both statements use optimality in the full
lattice, independently of any given finite family. -/
namespace Hex.Honey.Grow
open Finset
variable {A B : Finset Pt} {k : ℕ}

theorem rigid_part (n : k=5 ∨ k=7) (x : Optimal A k) (y : Optimal B k) :
    ((maxima A).card=(maxima B).card ↔ leadPair k A=leadPair k B) ∧
      (leadPair k A=leadPair k B ↔ ∀ j, frequency A j=frequency B j) := by
  rcases n with rfl|rfl
  · exact summary5.rigid (cover5 _ x) (cover5 _ y)
  exact summary7.rigid (cover7 _ x) (cover7 _ y)

theorem rigidity_until_five (h : 1 ≤ k) (z : k ≤ 5) (x : Optimal A k) (y : Optimal B k) :
    ((∀ j, frequency A j=frequency B j) ↔ leadPair k A=leadPair k B) ∧
    (massLead k A=massLead k B → ∀ j, frequency A j=frequency B j) := by
  rcases (show k ≤ 4 ∨ k=5 by omega) with b|b
  · exact ⟨leading_complete h b x y,early_massLead h b x y⟩
  have r := rigid_part (.inl b) x y
  exact ⟨r.2.symm,fun e => r.2.mp (r.1.mp (congrArg Prod.fst e))⟩

def PrefixFails (l k : ℕ) : Prop :=
  ∃ A B, Optimal A k ∧ Optimal B k ∧
    (∀ j < k+l, frequency A j=frequency B j) ∧ ¬(∀ j, frequency A j=frequency B j)

def TotalFails (k : ℕ) : Prop :=
  ∃ A B, Optimal A k ∧ Optimal B k ∧ massLead k A=massLead k B ∧
    ¬(∀ j, frequency A j=frequency B j)

theorem first_prefix_failure :
    (PrefixFails 2 6 ∧ PrefixFails 3 6) ∧
    ∀ k, 1 ≤ k → (PrefixFails 2 k ∨ PrefixFails 3 k) → 6 ≤ k := by
  constructor
  · obtain ⟨A,B,x,y,_,_,_,_,w,r,s,_⟩ := no_short_reconstruction
    have d : ¬(∀ j, frequency A j=frequency B j) := fun e =>
      (by decide : 3672 ≠ 3736) (r.symm.trans ((e _).trans s))
    exact ⟨⟨A,B,x,y,fun j h => w j (by omega),d⟩,⟨A,B,x,y,w,d⟩⟩
  intro k h b
  by_contra! m
  rcases b with ⟨A,B,x,y,w,d⟩|⟨A,B,x,y,w,d⟩ <;>
    exact d ((rigidity_until_five h (by omega) x y).1.mpr
      (Prod.ext (w k (by omega)) (w (k+1) (by omega))))

theorem first_total_failure :
    TotalFails 6 ∧ ∀ k, 1 ≤ k → TotalFails k → 6 ≤ k := by
  constructor
  · obtain ⟨A,B,x,y,_,r,s,u,v,p,q⟩ := mass_and_first_fail
    exact ⟨A,B,x,y,Prod.ext (r.trans s.symm) (u.trans v.symm),fun e =>
      (by decide : 1152 ≠ 1120) (p.symm.trans ((e _).trans q))⟩
  rintro k h ⟨A,B,x,y,u,d⟩
  by_contra! m
  exact d ((rigidity_until_five h (by omega) x y).2 u)

theorem recovery_at_seven :
    ¬ PrefixFails 2 7 ∧ ¬ PrefixFails 3 7 ∧ ¬ TotalFails 7 := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨A,B,x,y,w,d⟩
    exact d ((rigid_part (.inr rfl) x y).2.mp
      (Prod.ext (w 7 (by decide)) (w 8 (by decide))))
  · rintro ⟨A,B,x,y,w,d⟩
    exact d ((rigid_part (.inr rfl) x y).2.mp
      (Prod.ext (w 7 (by decide)) (w 8 (by decide))))
  rintro ⟨A,B,x,y,e,d⟩
  have r := rigid_part (.inr rfl) x y
  exact d (r.2.mp (r.1.mp (congrArg Prod.fst e)))
end Hex.Honey.Grow