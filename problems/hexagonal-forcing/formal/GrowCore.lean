import CoreStep

/-! Passing from a locally checked table to a complete list of cores. -/
namespace Hex.Honey.Grow
open Finset
def Level (n : ℕ) (S : Stock) : Prop := ∀ A : Finset Pt, Meets A → Sharp A → n ≤ A.card →
  ∃ B ∈ S, ∃ c, ∃ F : Chart c, B.toFinset.image F.f ⊆ A ∧
    Sharp (B.toFinset.image F.f) ∧ (B.toFinset.image F.f).card=n

def Ready (S : Stock) (B : List Pt) : Prop :=
  B.Nodup ∧ ∀ x ∈ B, ∀ j : I, ∃ m, moveOK S B x (x+dir j) m=true

def rows (S : Stock) (B : List Pt) : List Pt → List (List Move) → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs,r::rs =>
    ((List.finRange 6).all fun j =>
      match r[j.val]? with
      | some m => moveOK S B x (x+dir j) m
      | none => false) && rows S B xs rs

def ticket (S : Stock) (B : List Pt) (T : List (List Move)) :=
  decide B.Nodup && rows S B B T

variable {S R : Stock} {B : List Pt} {n : ℕ}

theorem rows_sound {T : List (List Move)} {xs : List Pt} (h : rows S B xs T=true) :
    ∀ x ∈ xs, ∀ j : I, ∃ m, moveOK S B x (x+dir j) m=true := by
  induction xs generalizing T with
  | nil => simp
  | cons x xs ih =>
    cases T with
    | nil => contradiction
    | cons r rs =>
      rw [rows,Bool.and_eq_true] at h
      intro u y j
      rcases List.mem_cons.mp y with rfl|y
      · have t := List.all_eq_true.mp h.1 j (List.mem_finRange _)
        split at t
        · exact ⟨_,t⟩
        · contradiction
      · exact ih h.2 u y j

theorem checked (S : Stock) (B : List Pt) (T : List (List Move))
    (h : ticket S B T=true) : Ready S B := by
  rw [ticket,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,rows_sound h.2⟩

theorem seed : Level 1 [[(0,0)]] := by
  intro A k q h
  obtain ⟨p,m⟩ := card_pos.mp h
  let F := Chart.base (c:=false) p 0 (by decide +kernel)
  refine ⟨[(0,0)],by simp,_,F,?_⟩
  have u : F.f (0,0)=p := add_zero p
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,image_singleton,u,card_singleton]
  exact ⟨singleton_subset_iff.mpr m,sharp_start k q m,trivial⟩

theorem advance (start : Level n R) (g : 0 < n) (ok : ∀ B ∈ R, Ready S B) :
    Level (n+1) S := by
  intro A k q h
  obtain ⟨B,w,c,F,s,b,z⟩ := start A k q (by omega)
  obtain ⟨x,m,p,a,v,l⟩ := extend_core k (card_pos.mp (by omega)) s (by
    intro u
    rw [u] at z
    omega)
  obtain ⟨u,mu,rfl⟩ := mem_image.mp m
  obtain ⟨j,rfl⟩ := F.back l
  obtain ⟨nd,o⟩ := ok B w
  obtain ⟨t,r⟩ := o u (List.mem_toFinset.mp mu) j
  obtain ⟨d,C,y,e,G,i⟩ := move_sound F k q s b nd (List.mem_toFinset.mp mu) ⟨j,rfl⟩ a v t r
  refine ⟨C,y,e,G,?_⟩
  rw [← i,card_insert_of_notMem v,z]
  exact ⟨insert_subset a s,d,rfl⟩

theorem complete (g : Level n S) {A : Finset Pt} (k : Meets A) (h : Sharp A) (e : A.card=n) :
    ∃ B ∈ S, ∃ c, ∃ F : Chart c, A=B.toFinset.image F.f := by
  obtain ⟨B,w,c,F,s,_,a⟩ := g A k h e.ge
  exact ⟨B,w,c,F,(eq_of_subset_of_card_le s (a.trans e.symm).ge).symm⟩

theorem sector {Y : Type} [Fintype Y] (Q : Sector Y) (g : Level n S)
    (h : Q.Compact) (d : Q.data.D=0) (e : Q.core.card=n) :
    ∃ B ∈ S, ∃ c, ∃ F : Chart c, Q.core=B.toFinset.image F.f :=
  complete g (Q.core_flat (Q.neutral h d).2.1).linked (Q.core_sharp h d) e

end Hex.Honey.Grow
