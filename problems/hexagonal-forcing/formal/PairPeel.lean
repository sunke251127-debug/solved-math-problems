import PairTransfer

/-! Expand just the first deviation, leaving an exact suffix. -/
namespace Hex.Honey.Radial
open Finset Charge
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {R : Type} [CommRing R] {L W : List ℕ} {n k a b d r i j : ℕ}

def blank (z : R) (n : ℕ) (u : Vec R) := across z (List.replicate n 0) u
def away (z : R) (W : List ℕ) (v : Vec R) := (across z W.reverse v).a

def firstTerm (z : R) (W : List ℕ) (u v : Vec R) :=
  ∑ i ∈ range W.length, (code W i:R)*(blank z i u).a*away z (W.drop (i+1)) v

theorem line_peel (z : R) (W : List ℕ) (d : ℕ) (u v : Vec R) :
    line z (d::W) u v=line z (0::W) u v+delta z*↑(amount d)*u.a*away z W v := by
  simp only [line,dot,panel,away,show amount 0=0 from rfl,Int.cast_zero]
  ring

theorem blank_succ (z : R) (i : ℕ) (u : Vec R) :
    blank z (i+1) u=blank z i (advance z 0 u) := by
  rw [blank,List.replicate_succ,across,blank]

theorem blank_last (z : R) (i : ℕ) (u : Vec R) :
    blank z (i+1) u=advance z 0 (blank z i u) := by
  rw [blank,List.replicate_add,across_append]
  rfl

theorem first_cons (z : R) (d : ℕ) (W : List ℕ) (u v : Vec R) :
    firstTerm z (d::W) u v=firstTerm z W (advance z 0 u) v+
      ↑(amount d)*u.a*away z W v := by
  rw [firstTerm,List.length_cons,sum_range_succ',firstTerm]
  simp only [code_tail,code_head,List.drop_succ_cons,List.drop_zero,blank_succ]
  rfl

theorem first_expansion (z : R) (W : List ℕ) (u v : Vec R) :
    line z W u v=line z (List.replicate W.length 0) u v+delta z*firstTerm z W u v := by
  induction W generalizing u with
  | nil => simp [line,firstTerm]
  | cons d W ih =>
    rw [line_peel,first_cons,List.length_cons,List.replicate_succ]
    by_cases h : W=[]
    · rw [h]
      simp only [List.length_nil,List.replicate_zero,firstTerm,range_zero,sum_empty]
      ring
    rw [line_tail _ _ h,ih,line_tail _ _ (show List.replicate W.length 0≠[] by simpa using h)]
    ring

theorem away_cons (z : R) (d : ℕ) (W : List ℕ) (v : Vec R) :
    away z (d::W) v=line z (d::W) (joint z (tip R)) v := by
  rw [away,List.reverse_cons,across_append,across,across,line,dot_panel,dot_joint]
  simp [dot,tip,advance]

theorem away_expansion (z : R) (W : List ℕ) (v : Vec R) :
    away z W v=(blank z W.length v).a+delta z*firstTerm z W (joint z (tip R)) v := by
  cases W with
  | nil => simp [firstTerm,away,blank]
  | cons d W =>
    rw [away_cons,first_expansion,List.length_cons,List.replicate_succ,← away_cons,
      away,← List.replicate_succ,List.reverse_replicate,blank]

end Hex.Honey.Radial