import LeafCases
import EveryCore

/-! Neighbour growth without a sharp perimeter assumption. A positive
defect may introduce triangles or chords so only old cells are skipped. -/
namespace Hex.Honey.Grow
open Finset
variable {n : ℕ} {A : Finset Pt} {S T : Stock} {B : List Pt} {x p : Pt}

def LooseLevel (n : ℕ) (S : Stock) := ∀ A : Finset Pt, Meets A → n ≤ A.card →
  ∃ B ∈ S, ∃ c, ∃ F : Chart c, B.toFinset.image F.f ⊆ A ∧ (B.toFinset.image F.f).card=n

def NextCell (S : Stock) (B : List Pt) (p : Pt) :=
  p ∈ B ∨ ∃ C ∈ S, ∃ g : Pose, aligned C (p::B) g=true

def AllNext (S : Stock) (B : List Pt) :=
  ∀ x ∈ B, ∀ j : I, NextCell S B (x+dir j)

def patchCheck (S : Stock) (B : List Pt) (p : Pt) (m : Move) : Bool :=
  match m with
  | .old => decide (p ∈ B)
  | .put i g =>
    match S[i]? with
    | none => false
    | some C => aligned C (p::B) g
  | _ => false

theorem next_of_check {m : Move} (h : patchCheck S B p m=true) : NextCell S B p := by
  cases m with
  | old => exact .inl (of_decide_eq_true h)
  | put i g =>
    rw [patchCheck] at h
    split at h
    next => contradiction
    next C e => exact .inr ⟨_,List.mem_of_getElem? e,g,h⟩
  | _ => contradiction

def checkLine (S : Stock) (B : List Pt) (x : Pt) (r : List Move) :=
  (List.finRange 6).all fun j =>
    match r[j.val]? with
    | some m => patchCheck S B (x+dir j) m
    | none => false

def checkMoves (S : Stock) (B : List Pt) : List Pt → List (List Move) → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs,r::rs => checkLine S B x r && checkMoves S B xs rs

theorem moves_all (R : List (List Move)) (h : checkMoves S B B R=true) : AllNext S B := by
  change ∀ x ∈ B, ∀ j : I, NextCell S B (x+dir j)
  generalize B=L at h ⊢
  -- Keep the original body fixed while reading the rows.
  revert R
  suffices ∀ X R, checkMoves S L X R=true → ∀ x ∈ X, ∀ j : I, NextCell S L (x+dir j) from
    this L
  intro X
  induction X with
  | nil => simp
  | cons x xs ih =>
    intro r h y m j
    cases r with
    | nil => contradiction
    | cons a b =>
      obtain ⟨w,z⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp m with rfl|e
      · have f := List.all_eq_true.mp w j (List.mem_finRange _)
        split at f
        · exact next_of_check f
        contradiction
      exact ih _ z y e j

theorem loose1 : LooseLevel 1 [[(0,0)]] := by
  intro A _ h
  obtain ⟨p,m⟩ := card_pos.mp h
  let F := Chart.base (c:=false) p 0 (by decide +kernel)
  refine ⟨[(0,0)],by simp,_,F,?_⟩
  have u : F.f (0,0)=p := add_zero p
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,image_singleton,u,card_singleton]
  exact ⟨singleton_subset_iff.mpr m,trivial⟩

theorem loose_next (a : LooseLevel n S) (u : 0<n) (all : OnStock (AllNext T) S) :
    LooseLevel (n+1) T := by
  intro A k h
  obtain ⟨B,w,c,F,s,z⟩ := a A k (by omega)
  obtain ⟨p,m,q,b,d,l⟩ := extend_core k (card_pos.mp (by omega)) s (by
    intro e;rw [e] at z;omega)
  obtain ⟨x,r,rfl⟩ := mem_image.mp m
  obtain ⟨j,rfl⟩ := F.back l
  rcases all B w x (List.mem_toFinset.mp r) j with v|⟨C,y,g,f⟩
  · exact (d (mem_image_of_mem _ (List.mem_toFinset.mpr v))).elim
  refine ⟨C,y,_,F.comp g.chart,?_⟩
  change C.toFinset.image (F.f ∘ g.chart.f) ⊆ A ∧
    (C.toFinset.image (F.f ∘ g.chart.f)).card=n+1
  rw [funext g.action,← image_image,← map_list,same_iff.mp f,List.toFinset_cons,
    image_insert,card_insert_of_notMem d,z]
  exact ⟨insert_subset b s,rfl⟩

theorem LooseLevel.list (a : LooseLevel n S) (k : Meets A) (h : A.card=n) :
    ∃ B ∈ S, ∃ c, ∃ F : Chart c, A=B.toFinset.image F.f := by
  obtain ⟨B,m,c,F,w,d⟩ := a A k h.ge
  exact ⟨B,m,c,F,(eq_of_subset_of_card_le w (d.trans h.symm).ge).symm⟩

end Hex.Honey.Grow
