import Ascent.Structure
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

namespace Ascent

/-- Values straddling the cut between the past and the unread suffix. -/
def pending (p w : List Nat) : Finset Nat := p.toFinset ∩ w.toFinset

def leastPending (s : Finset Nat) : Nat := if h : s.Nonempty then s.min' h else 0

theorem repeated_is_least {p s : List Nat} {x : Nat} (hw : AvoidsABA (p ++ x::s))
    (hx : x ∈ p) : leastPending (pending p (x::s)) = x := by
  have hx' : x ∈ pending p (x::s) := by simp [pending,hx]
  have hne : (pending p (x::s)).Nonempty := ⟨x,hx'⟩
  rw [leastPending, dif_pos hne]
  apply Nat.le_antisymm (Finset.min'_le _ _ hx')
  by_contra! hlt
  let a := (pending p (x::s)).min' hne
  have ha : a ∈ pending p (x::s) := Finset.min'_mem _ _
  obtain ⟨hap,has⟩ : a ∈ p ∧ (a = x ∨ a ∈ s) := by simpa [pending] using ha
  have has' : a ∈ s := has.resolve_left (Nat.ne_of_lt hlt)
  have h₁ : [a].Sublist p := List.singleton_sublist.mpr hap
  have h₂ : [x,a].Sublist (x::s) := (List.singleton_sublist.mpr has').cons₂ x
  exact hw a x hlt (h₁.append h₂)

theorem pending_step (p s : List Nat) (x : Nat) :
    pending (p ++ [x]) s =
      if x ∈ s then insert x (pending p (x::s)) else (pending p (x::s)).erase x := by
  ext y
  by_cases h : x ∈ s <;> by_cases hy : y = x <;> simp_all [pending]

/-- Two flags at each position: is this the first and/or last visit? The
    second flag below is true precisely when a later visit remains. -/
def flags (seen : Finset Nat) : List Nat → List (Bool × Bool)
  | [] => []
  | x::s => (decide (x ∉ seen), decide (x ∈ s)) :: flags (insert x seen) s

def newLabels (seen : Finset Nat) : List Nat → List Nat
  | [] => []
  | x::s => if x ∈ seen then newLabels (insert x seen) s
            else x :: newLabels (insert x seen) s

def decodeFlags (openLabels : Finset Nat) (news : List Nat) :
    List (Bool × Bool) → List Nat
  | [] => []
  | (fresh,again)::rest =>
    let x := if fresh then news.headD 0 else leastPending openLabels
    x :: decodeFlags (if again then insert x openLabels else openLabels.erase x)
      (if fresh then news.tail else news) rest

theorem decode_flags (p w : List Nat) (h : AvoidsABA (p ++ w)) :
    decodeFlags (pending p w) (newLabels p.toFinset w) (flags p.toFinset w) = w := by
  induction w generalizing p with
  | nil => rfl
  | cons x s ih =>
    have h' : AvoidsABA ((p ++ [x]) ++ s) := by simpa using h
    have step := ih (p ++ [x]) h'
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      pending_step] at step
    by_cases hx : x ∈ p
    · have hm := repeated_is_least h hx
      simpa [decodeFlags, flags, newLabels, hx, hm] using congrArg (List.cons x) step
    · simpa [decodeFlags, flags, newLabels, hx] using congrArg (List.cons x) step

theorem flags_and_labels_injective {u v : List Nat} (hu : AvoidsABA u) (hv : AvoidsABA v)
    (hf : flags ∅ u = flags ∅ v) (hn : newLabels ∅ u = newLabels ∅ v) : u = v := by
  have h₁ := decode_flags [] u (by simpa using hu)
  have h₂ := decode_flags [] v (by simpa using hv)
  simp [pending] at h₁ h₂
  rw [hf, hn] at h₁
  exact h₁.symm.trans h₂

private def flagWords : Nat → Finset (List (Bool × Bool))
  | 0 => {[]}
  | n+1 => (Finset.univ.product (flagWords n)).image (fun p => p.1 :: p.2)

private theorem card_flagWords (n : Nat) : (flagWords n).card = 4 ^ n := by
  induction n with
  | zero => simp [flagWords]
  | succ n ih =>
    rw [flagWords, Finset.card_image_of_injective]
    · calc
        _ = (Finset.univ : Finset (Bool × Bool)).card * (flagWords n).card :=
          Finset.card_product _ _
        _ = _ := by simp [ih, pow_succ, Nat.mul_comm]
    · rintro ⟨a,u⟩ ⟨b,v⟩ h
      simpa using h

private theorem flags_mem (seen : Finset Nat) (w : List Nat) :
    flags seen w ∈ flagWords w.length := by
  induction w generalizing seen with
  | nil => simp [flags,flagWords]
  | cons a s ih =>
    apply Finset.mem_image.mpr
    exact ⟨((decide (a ∉ seen),decide (a ∈ s)), flags (insert a seen) s),
      Finset.mem_product.mpr ⟨Finset.mem_univ _,ih (insert a seen)⟩,rfl⟩

/-- At fixed first-visit labels, the possible repetition patterns cost at
    most four choices per position, independently of the alphabet size. -/
theorem repetition_bound (S : Finset (List Nat)) (n : Nat) (labels : List Nat)
    (hS : ∀ w ∈ S, w.length = n ∧ AvoidsABA w ∧ newLabels ∅ w = labels) :
    S.card ≤ 4 ^ n := by
  rw [← card_flagWords]
  apply Finset.card_le_card_of_injOn (flags ∅)
  · intro w hw
    rw [← (hS w hw).1]
    exact flags_mem _ _
  · intro u hu v hv he
    exact flags_and_labels_injective (hS u hu).2.1 (hS v hv).2.1 he
      ((hS u hu).2.2.trans (hS v hv).2.2.symm)

end Ascent
