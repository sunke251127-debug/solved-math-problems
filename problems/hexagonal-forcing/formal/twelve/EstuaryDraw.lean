import FrameBook

/-! Choose multisets of labelled areas with a fixed total fee. Pruning an overspent prefix cannot remove a permitted multiset. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Estuary
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m n r h : ℕ}

abbrev Tag := ℕ × ℕ
abbrev Roll := List Tag

def labelsFor (r : ℕ) : Roll :=
  sizes.flatMap fun x => ((List.range (r+1)).filter fun f => lower x ≤ f).map (x,·)

def takeFirst (next : Roll → ℕ → List Roll) : Roll → ℕ → List Roll
  | [], _ => []
  | x::l, r =>
      (if x.2≤r then (next (x::l) (r-x.2)).map (x :: ·) else []) ++ takeFirst next l r

def rolls : ℕ → Roll → ℕ → List Roll
  | 0, _, r => if r=0 then [[]] else []
  | n+1, l, r => takeFirst (rolls n) l r

theorem distribute {l p : Roll} (a : l.length=n) (m : l ⊆ p) (f : (l.map Prod.snd).sum=r) :
    ∃ z ∈ rolls n p r, z.Perm l := by
  induction n generalizing l p r with
  | zero =>
    rw [List.length_eq_zero_iff.mp a] at f ⊢
    rw [← f]
    exact ⟨[],by simp [rolls],.nil⟩
  | succ n ih =>
    rw [rolls]
    induction p with
    | nil =>
      cases l with
      | nil => simp at a
      | cons x xs => exact (List.not_mem_nil (m List.mem_cons_self)).elim
    | cons x p step =>
      rw [takeFirst]
      by_cases v : x ∈ l
      · have u := List.perm_cons_erase v
        rw [(u.map Prod.snd).sum_eq,List.map_cons,List.sum_cons] at f
        obtain ⟨z,c,d⟩ := ih (l:=l.erase x) (r:=r-x.2)
          (by rw [List.length_erase_of_mem v,a];omega) ((List.erase_subset ..).trans m) (by omega)
        rw [if_pos (by omega : x.2≤r)]
        exact ⟨x::z,List.mem_append_left _ (List.mem_map.mpr ⟨z,c,rfl⟩),
          (d.cons x).trans u.symm⟩
      have b : l ⊆ p := by
        intro y g
        exact (List.mem_cons.mp (m g)).resolve_left (by rintro rfl;contradiction)
      obtain ⟨z,c,d⟩ := step b
      exact ⟨z,List.mem_append_right _ c,d⟩

def matchesSize (k : ℕ) (p : Roll) : Prop :=
  ((p.map Prod.fst).map ports).sum+1=2*k+p.length ∧
  p.length=2*((k-3)/4)+1+((p.map Prod.fst).map defect).sum

instance (k : ℕ) (p : Roll) : Decidable (matchesSize k p) := by
  unfold matchesSize
  infer_instance

def possible (k : ℕ) :=
  let r := (k-3)%4
  [0,1,2].flatMap fun d =>
    (rolls (2*((k-3)/4)+1+d) (labelsFor r) r).filter fun p => decide (matchesSize k p)

noncomputable def tab (D : World) (i : D.Area) : Tag := (i.val.card,D.fee i)

noncomputable def pool (D : World) := (univ : Finset D.Area).val.map (tab D)

end Estuary

end Hex.Honey.Books
