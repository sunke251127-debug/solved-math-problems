import EveryCore

/-! An indexed table for the last three neutral-core growth steps.
The page size affects the cost of proof checking only. Every
positive move is converted to a move in the ordinary flattened list. -/
namespace Hex.Honey.Grow
open Finset

abbrev Volumes := List (List Stock)

def pageAt (S : Volumes) (i : ℕ) : Stock :=
  ((S[i/200]?.getD [])[i/10%20]?).getD []

def paged (S : Volumes) (B : List Pt) (x p : Pt) : Move → Bool
  | .put i g => moveOK (pageAt S i) B x p (.put (i%10) g)
  | .old => moveOK [] B x p .old
  | .bump u => moveOK [] B x p (.bump u)
  | .chord u v => moveOK [] B x p (.chord u v)

variable {α : Type} {S : Volumes} {R : Stock} {x p : Pt} {B : List Pt} {m : Move} {i : ℕ}

theorem get_page {T : List (List α)} {u : α} (v : u ∈ (T[i]?.getD [])) : u ∈ T.flatten := by
  cases h : T[i]? with
  | none => simp [h] at v
  | some L =>
    rw [h] at v
    exact List.mem_flatten.mpr ⟨L,List.mem_of_getElem? h,v⟩

theorem page_member {C : List Pt} (v : C ∈ pageAt S i) : C ∈ S.flatten.flatten := by
  obtain ⟨L,y,e⟩ := List.mem_flatten.mp (get_page v)
  exact List.mem_flatten.mpr ⟨L,get_page y,e⟩

theorem paged_move (h : paged S B x p m=true) : ∃ t, moveOK S.flatten.flatten B x p t=true := by
  cases m with
  | old => exact ⟨.old,h⟩
  | bump u => exact ⟨.bump u,h⟩
  | chord u v => exact ⟨.chord u v,h⟩
  | put i g =>
    rw [paged,moveOK] at h
    split at h
    next => contradiction
    next C e =>
      obtain ⟨j,w⟩ := List.mem_iff_getElem?.mp (page_member (List.mem_of_getElem? e))
      exact ⟨.put j g,by rw [moveOK,w];exact h⟩

def checks (S : Volumes) (B : List Pt) : List Pt → List (List Move) → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs,r::rs =>
    ((List.finRange 6).all fun j =>
      match r[j.val]? with
      | some m => paged S B x (x+dir j) m
      | none => false) && checks S B xs rs

def tests (S : Volumes) (B : List Pt) (T : List (List Move)) :=
  decide B.Nodup && checks S B B T

theorem checks_sound {T : List (List Move)} {xs : List Pt} (h : checks S B xs T=true) :
    ∀ x ∈ xs, ∀ j : I, ∃ m, moveOK S.flatten.flatten B x (x+dir j) m=true := by
  induction xs generalizing T with
  | nil => simp
  | cons x xs ih =>
    cases T with
    | nil => contradiction
    | cons r rs =>
      rw [checks,Bool.and_eq_true] at h
      intro u y j
      rcases List.mem_cons.mp y with rfl|y
      · have t := List.all_eq_true.mp h.1 j (List.mem_finRange _)
        split at t
        · exact paged_move t
        contradiction
      exact ih h.2 u y j

theorem tested (S : Volumes) (B : List Pt) (T : List (List Move)) (v : tests S B T=true) :
    Ready S.flatten.flatten B := by
  rw [tests,Bool.and_eq_true,decide_eq_true_eq] at v
  exact ⟨v.1,checks_sound v.2⟩

variable {P : List Pt → Prop} {U : List Stock}

theorem OnStock.start {T : Stock} (x : OnStock P T) : OnStock P [T].flatten := by
  simpa using x

theorem OnStock.cons_page {T : Stock} (x : OnStock P T) (v : OnStock P U.flatten) :
    OnStock P (T::U).flatten := x.add v

theorem OnStock.start_book (x : OnStock P U.flatten) :
    OnStock P [U].flatten.flatten := by simpa using x

theorem OnStock.cons_book (x : OnStock P U.flatten) (v : OnStock P S.flatten.flatten) :
    OnStock P (U::S).flatten.flatten := by
  rw [List.flatten_cons,List.flatten_append]
  exact x.add v

end Hex.Honey.Grow
