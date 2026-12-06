import Ascent.RepeatCode
import Mathlib.Data.Finset.Sort

namespace Ascent

def openAfter (current : Finset Nat) : List Nat → List (Bool × Bool) → Finset Nat
  | x::xs, (_,again)::bits => openAfter (if again then insert x current else current.erase x) xs bits
  | _, _ => current

theorem openAfter_eq (p q s : List Nat) :
    openAfter (pending p (q++s)) q (flags p.toFinset (q++s)) = pending (p++q) s := by
  induction q generalizing p with
  | nil => simp [openAfter]
  | cons x q ih =>
    have step := ih (p++[x])
    simpa [flags,openAfter,pending_step] using step

theorem flags_drop (seen : Finset Nat) (p s : List Nat) :
    (flags seen (p++s)).drop p.length = flags (seen ∪ p.toFinset) s := by
  induction p generalizing seen with
  | nil => simp
  | cons a p ih => simp [flags,ih,Finset.union_insert,Finset.insert_union]

theorem decode_flags_take (p q s : List Nat) (h : AvoidsABA (p ++ (q++s))) :
    decodeFlags (pending p (q++s)) (newLabels p.toFinset q)
      ((flags p.toFinset (q++s)).take q.length) = q := by
  induction q generalizing p with
  | nil => simp [decodeFlags]
  | cons x q ih =>
    have h' : AvoidsABA ((p++[x]) ++ (q++s)) := by simpa using h
    have step := ih (p++[x]) h'
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, pending_step] at step
    by_cases hx : x ∈ p
    · have hm : leastPending (pending p (x :: (q++s))) = x :=
        repeated_is_least (s := q++s) h hx
      simpa [flags,newLabels,decodeFlags,hx,hm] using congrArg (List.cons x) step
    · simpa [flags,newLabels,decodeFlags,hx] using congrArg (List.cons x) step

theorem newLabels_of_nodup (seen : Finset Nat) (w : List Nat) (h : w.Nodup) :
    newLabels seen w = w.filter (fun y => decide (y ∉ seen)) := by
  induction w generalizing seen with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp h
    have he : s.filter (fun y => decide (y ∉ insert x seen)) =
        s.filter (fun y => decide (y ∉ seen)) := by
      apply List.filter_congr
      intro y hy
      have hne : y ≠ x := fun hxy => hx (hxy ▸ hy)
      simp [hne]
    by_cases he' : x ∈ seen
    · simp [newLabels,he',Finset.insert_eq_of_mem he',ih _ hs]
    · simp only [newLabels,if_neg he',ih _ hs,he,List.filter_cons]
      simp [he']

theorem sort_newLabels (seen : Finset Nat) (w : List Nat) (h : w.Pairwise (· < ·)) :
    (w.toFinset \ seen).sort (· ≤ ·) = newLabels seen w := by
  have hnd : w.Nodup := h.imp Nat.ne_of_lt
  rw [newLabels_of_nodup _ _ hnd]
  let f := w.filter (fun y => decide (y ∉ seen))
  have hf : f.toFinset = w.toFinset \ seen := by ext y; simp [f]
  rw [← hf]
  apply (List.toFinset_sort _ (hnd.filter _)).mpr
  exact (h.filter _).imp Nat.le_of_lt

/-- An actual decoder for a run. The only word-specific data needed beyond
    the past and fixed flag pattern is the set of new labels in this run. -/
def recoverRun (allBits : List (Bool × Bool)) (L : Nat) (past : List Nat)
    (fresh : Finset Nat) : List Nat :=
  decodeFlags (openAfter ∅ past allBits) (fresh.sort (· ≤ ·))
    ((allBits.drop past.length).take L)

theorem recoverRun_eq {p q s : List Nat} (hv : AvoidsABA (p++(q++s)))
    (hs : q.Pairwise (· < ·)) :
    recoverRun (flags ∅ (p++(q++s))) q.length p (q.toFinset \ p.toFinset) = q := by
  have h₁ := openAfter_eq [] p (q++s)
  simp [pending] at h₁
  unfold recoverRun
  rw [h₁, flags_drop, Finset.empty_union, sort_newLabels _ _ hs]
  simpa [pending] using decode_flags_take p q s hv

theorem flag_count_prefix (seen : Finset Nat) (q s : List Nat) :
    (((flags seen (q++s)).take q.length).countP Prod.fst) = (q.toFinset \ seen).card := by
  induction q generalizing seen with
  | nil => simp
  | cons x q ih =>
    have he : q.toFinset \ insert x seen = (q.toFinset \ seen).erase x := by
      ext a; simp; tauto
    by_cases hx : x ∈ seen
    · have hi : insert x seen = seen := Finset.insert_eq_of_mem hx
      have hu : insert x q.toFinset \ seen = q.toFinset \ seen := by ext y; simp; grind
      simp [flags, hx, hi, hu, ih]
    · have hu : insert x q.toFinset \ seen = insert x ((q.toFinset \ seen).erase x) := by
        ext y; simp; grind
      simp [flags, hx, ih, he, hu, Finset.card_insert_of_notMem, Nat.add_comm]

theorem flags_length (seen : Finset Nat) (w : List Nat) : (flags seen w).length = w.length := by
  induction w generalizing seen <;> simp_all [flags]

end Ascent
