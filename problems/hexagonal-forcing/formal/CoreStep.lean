import Growth
import Positions
import Affine

/-! A small proof checker for growing a neutral core, modulo the dihedral
group and translations. Rejected moves carry a local, geometric witness. -/
namespace Hex.Honey.Grow
open Finset
abbrev Stock := List (List Pt)
inductive Move where
  | old
  | bump (u : Pt)
  | chord (u v : Pt)
  | put (i : ℕ) (g : Pose)

def moveOK (S : Stock) (B : List Pt) (x p : Pt) : Move → Bool
  | .old => decide (p ∈ B)
  | .bump u => decide (Adj p u ∧ ¬(u=x ∨ Adj x u)) && Seat.wall B u
  | .chord u v => decide (Adj p u ∧ ¬(u=x ∨ Adj x u)) && Seat.wall B v &&
      decide (Adj u v ∧ v ≠ p ∧ ¬(v=x ∨ Adj x v))
  | .put i g =>
    match S[i]? with
    | none => false
    | some C => decide (C.length ≤ B.length+1) && (p::B).all fun a => decide (a ∈ C.map g.map)

variable {A : Finset Pt} {B : List Pt} {c : Bool} (F : Chart c) {S : Stock} {x p : Pt}

theorem outside {u} (n : ¬(u=x ∨ Adj x u)) : F.f u ∉ wheel (F.f x) := by
  intro h
  exact n ((in_wheel.mp h).imp (fun a => F.inj a) (fun a => F.reflect a))

theorem move_sound (k : Meets A) (q : Sharp A) (s : B.toFinset.image F.f ⊆ A)
    (h : Sharp (B.toFinset.image F.f)) (nd : B.Nodup) (m : x ∈ B) (a : Adj x p)
    (b : F.f p ∈ A) (n : F.f p ∉ B.toFinset.image F.f)
    (proof : Move) (ok : moveOK S B x p proof=true) :
    Sharp (insert (F.f p) (B.toFinset.image F.f)) ∧
      ∃ C ∈ S, ∃ e, ∃ G : Chart e,
        insert (F.f p) (B.toFinset.image F.f)=C.toFinset.image G.f := by
  obtain ⟨y,d,t⟩ := sharp_step k q s h (mem_image_of_mem _ (List.mem_toFinset.mpr m))
    (F.adj a) b n
  refine ⟨y,?_⟩
  have u {v} (w : Adj p v ∧ ¬(v=x ∨ Adj x v)) : F.f v ∈ front (F.f x) (F.f p) :=
    mem_sdiff.mpr ⟨mem_nbr.mpr (F.adj w.1),outside F w.2⟩
  cases proof with
  | old =>
    exact (n (mem_image_of_mem _ (List.mem_toFinset.mpr (of_decide_eq_true ok)))).elim
  | bump v =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact (disjoint_left.mp d (u (of_decide_eq_true a)) (Seat.wall_in b)).elim
  | chord v w =>
    simp only [moveOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases t _ (u ok.1.1) _ (Seat.wall_in ok.1.2) (F.adj ok.2.1) with r|r
    · exact (ok.2.2.1 (F.inj r)).elim
    exact (outside F ok.2.2.2 r).elim
  | put i g =>
    rw [moveOK] at ok
    split at ok
    next => contradiction
    next C e =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      refine ⟨C,List.mem_of_getElem? e,_,F.comp g.chart,?_⟩
      apply eq_of_subset_of_card_le
      · intro u y
        have z : ∃ v ∈ p::B, F.f v=u := by
          rcases mem_insert.mp y with rfl|j
          · exact ⟨_,List.mem_cons_self,rfl⟩
          obtain ⟨v,b,rfl⟩ := mem_image.mp j
          exact ⟨v,List.mem_cons_of_mem _ (List.mem_toFinset.mp b),rfl⟩
        obtain ⟨v,b,rfl⟩ := z
        obtain ⟨w,l,rfl⟩ := List.mem_map.mp (of_decide_eq_true (List.all_eq_true.mp ok.2 v b))
        exact mem_image.mpr ⟨w,List.mem_toFinset.mpr l,congrArg F.f (g.action w)⟩
      rw [card_insert_of_notMem n,card_image_of_injective _ F.inj,List.toFinset_card_of_nodup nd]
      exact card_image_le.trans ((List.toFinset_card_le (l:=C)).trans ok.1)
end Hex.Honey.Grow
