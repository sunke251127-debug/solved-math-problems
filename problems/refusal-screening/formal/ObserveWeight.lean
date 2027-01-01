import ObserveCore

namespace Screening.Observation
open Finset
variable {ι V : Type} [DecidableEq ι] {F P : Finset ι} {k : ℕ} {a b : ι}
  {e : (ι → Bool) → V → Bool} {S : Finset V} {c : Bool}

theorem put_else (x : ι → Bool) (v : Bool) (h : a ≠ b) :
    put x b v a = x a := if_neg h

theorem put_self (x : ι → Bool) (v : Bool) (a : ι) :
    put x a v a = v := if_pos rfl

theorem mass_set (ha : a ∈ F) (x : ι → Bool) (v : Bool) :
    mass F (put x a v) = mass (F.erase a) x + (if v then 1 else 0) := by
  rw [mass_drop ha,put_self]
  exact congrArg (fun r => r + (if v then 1 else 0))
    (mass_more (fun i hi => put_else x v (mem_erase.mp hi).1))

theorem majority (ha : a ∈ F) (h : balanced F k) :
    ∃ v : Bool, ∃ j : ℕ, balanced (F.erase a) j ∧ k=j+(if v then 1 else 0) := by
  have r := card_erase_add_one ha
  unfold balanced at *
  by_cases hl : F.card ≤ 2*k
  · refine ⟨true,k-1,?_⟩
    simp only [if_true]
    omega
  refine ⟨false,k,?_,rfl⟩
  omega

theorem twin_size (ha : a ∈ F) (hb : b ∈ F) (ne : a ≠ b) :
    ((F.erase b).erase a).card+2=F.card := by
  have u := card_erase_add_one hb
  have v := card_erase_add_one (mem_erase.mpr ⟨ne,ha⟩ : a ∈ F.erase b)
  omega

theorem twin_weight (ha : a ∈ F) (hb : b ∈ F) (ne : a ≠ b) (h : balanced F k) :
    balanced ((F.erase b).erase a) (k-1) ∧ k-1+1=k := by
  have v := twin_size ha hb ne
  unfold balanced at *
  omega

theorem twin_mass (ha : a ∈ F) (hb : b ∈ F) (ne : a ≠ b)
    (x : ι → Bool) :
    mass F (put x b (!x a)) = mass ((F.erase b).erase a) x + 1 := by
  rw [mass_set hb,mass_drop (mem_erase.mpr ⟨ne,ha⟩ : a ∈ F.erase b) x]
  cases x a <;> simp

theorem leaf_bound (dis : Disjoint F P) (h : balanced F k)
    (ok : solves .leaf F P k e) : price F P=0 := by
  have hp : P=∅ := by
    by_contra a0
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr a0
    obtain ⟨x,hx⟩ := mass_witness (balanced_range h)
    have z : mass F (put x a (!x a))=k := by
      rw [← hx]
      exact mass_more fun i hi => put_else _ _ (fun p => disjoint_left.mp dis (p ▸ hi) ha)
    have eq := ok x _ hx z trivial a (mem_union_right _ ha)
    rw [put_self] at eq
    cases u : x a <;> simp [u] at eq
  have hf : F.card ≤ 1 := by
    by_contra w
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < F.card by omega)
    have get (v : Bool) : ∃ x : ι → Bool, mass F x = k ∧ x a = v := by
      have d := card_erase_add_one ha
      have f : 0 < k ∧ k ≤ (F.erase a).card := by
        unfold balanced at h
        omega
      obtain ⟨y,hy⟩ := mass_witness (F := F.erase a)
        (k := k-(if v then 1 else 0)) (by omega)
      refine ⟨put y a v,?_,put_self _ _ _⟩
      rw [mass_set ha,hy]
      split <;> omega
    obtain ⟨x,p,r⟩ := get true
    obtain ⟨y,q,s⟩ := get false
    have u := ok x y p q trivial a (mem_union_left _ ha)
    simp [r,s] at u
  unfold price
  rw [hp,card_empty]
  omega

end Screening.Observation
