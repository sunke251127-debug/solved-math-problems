import ObserveReply

namespace Screening.Observation
open Finset
variable {ι V : Type} [DecidableEq ι] {F P : Finset ι} {k : ℕ} {a b : ι}
  {e : (ι → Bool) → V → Bool} {S : Finset V} {c : Bool}

theorem price_bound (q : Query V) (dis : Disjoint F P) (h : balanced F k)
    (l : allLegal F P e) (ok : solves q F P k e) : price F P ≤ depth q := by
  induction q generalizing F P k e with
  | leaf => exact (leaf_bound dis h ok).le
  | node S c yes no ih iy =>
    obtain ⟨F',P',j,L,g,p,w,r,size,copy,left|right⟩ := reply dis h l S c
    · have a : solves yes F' P' j (e ∘ L) := by
        intro x y hx hy t i hi
        obtain ⟨m,k'⟩ := copy i hi
        rw [← k' x,← k' y]
        exact ok _ _ (size x hx) (size y hy) (.inl ⟨left x,left y,t⟩) i m
      exact r.trans (Nat.succ_le_succ ((ih g p w a).trans (le_max_left _ _)))
    have a : solves no F' P' j (e ∘ L) := by
      intro x y hx hy t i hi
      obtain ⟨m,k'⟩ := copy i hi
      rw [← k' x,← k' y]
      exact ok _ _ (size x hx) (size y hy) (.inr ⟨right x,right y,t⟩) i m
    exact r.trans (Nat.succ_le_succ ((iy g p w a).trans (le_max_right _ _)))

theorem homogeneous_lower [Fintype ι] {m : ℕ} (q : Query ι)
    (size : Fintype.card ι = 2*m)
    (identify : ∀ x y : ι → Bool, mass univ x=m → mass univ y=m → same q x y → x=y) :
    2*m-1 ≤ depth q := by
  have l : allLegal (univ : Finset ι) ∅ (fun x => x) :=
    fun i => .inr (.inr (.inr ⟨i,mem_univ i,fun _ => rfl⟩))
  have d : Disjoint (univ : Finset ι) ∅ := disjoint_empty_right _
  have h : balanced (univ : Finset ι) m := by
    unfold balanced
    rw [card_univ,size]
    omega
  have s : solves q univ ∅ m (fun x => x) :=
    fun x y hx hy a i _ => congrFun (identify x y hx hy a) i
  have b := price_bound q d h l s
  simpa only [price,card_univ,size,card_empty,Nat.add_zero] using b

end Screening.Observation
