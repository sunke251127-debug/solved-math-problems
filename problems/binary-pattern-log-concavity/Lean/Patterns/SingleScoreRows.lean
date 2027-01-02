import Patterns.SingleScoreSigns

/-!
# Explicit score-zero, one and two counts for arbitrary activity

Remove the initial offset before applying the shift identities.
One orientation needs a tiling index of three, all the others at
most two. No lower bound on the support of a neighbor is needed.
-/

noncomputable section
namespace Patterns.Weighted.SingleScore
open First FiniteAxis

variable {Z : ℝ} (w : Family Z) (m : Model Z) {p : ℕ}

theorem words (n k : ℕ) (hn : 1 ≤ n) :
    w.words n k = row w.model (w.a+w.b) (k+w.model.degreeShift) (n-w.offset)
      (k+w.model.rowShift) 0 := by
  have he : w.offset ≤ n := by unfold Family.offset; split <;> omega
  rw [w.words_eq_entry n k hn,entry,row_shift,if_pos he]

theorem zero (p s n a : ℕ) : row m p s n 0 a = shifted n s a := by rw [row]

theorem two (hp : 1 ≤ p) (s n a : ℕ) :
    row m p s n 2 a =
      shifted n (s+2) a - 2*shifted n (s+2) (a+p) + shifted n (s+2) (a+2*p) +
      m.z * shifted n s (a+p) +
      m.boundary * (shifted n (s+1) a - shifted n (s+1) (a+p)) := by
  rw [step m hp s n 0 a,one m hp,one m hp,zero,show a+p+p=a+2*p by omega]
  ring

theorem three (hp : 1 ≤ p) (s n : ℕ) :
    row m p s n 3 0 =
      shifted n (s+3) 0 - 3*shifted n (s+3) p + 3*shifted n (s+3) (2*p) -
      shifted n (s+3) (3*p) + 2*m.z*(shifted n (s+1) p - shifted n (s+1) (2*p)) +
      m.boundary * (shifted n (s+2) 0 - 2*shifted n (s+2) p +
        shifted n (s+2) (2*p) + m.z * shifted n s p) := by
  rw [step m hp s n 1 0,two m hp,two m hp,one m hp]
  simp only [zero_add,show p+p=2*p by omega,show p+2*p=3*p by omega]
  ring

def determinant (n : ℕ) :=
  detOne (↑(w.a+w.b) : ℝ) w.z (w.words n 0) (w.words n 1) (w.words n 2)

theorem shift_zero (n : ℕ) : shifted n 0 0 = 1 := by simp [shifted]

theorem asc_eq (n : ℕ) (hn : 1 ≤ n) (hb : w.base = false) :
    determinant w n =
      let p := w.a+w.b
      let N := n-w.offset
      ascending p N (N-p:ℕ) (N-2*p:ℕ) w.z w.model.boundary := by
  have hr : w.model.rowShift = 0 := by simp [Family.model,hb]
  have hd : w.model.degreeShift = 0 := by simp [Family.model,hb]
  have hz : w.model.z = w.z := rfl
  simp only [determinant,words w n _ hn,hr,hd,add_zero,zero w.model,one w.model w.hp,
    two w.model w.hp,zero_add,shift_zero,hz,ascending]
  norm_num [s1,s2,s3,s4]

theorem desc_eq (n : ℕ) (hn : 1 ≤ n) (hb : w.base = true) (hu : w.start = true) :
    determinant w n =
      let p := w.a+w.b
      right p n (n-p:ℕ) (n-2*p:ℕ) w.z := by
  have hr : w.model.rowShift = 0 := by simp [Family.model,hb,hu]
  have hd : w.model.degreeShift = 1 := by simp [Family.model,hb,hu]
  have he : w.offset = 0 := by simp [Family.offset,hb,hu]
  have ht : w.model.boundary = 0 := by simp [Family.model,hb,hu]
  have hz : w.model.z = w.z := rfl
  simp only [determinant,words w n _ hn,hr,hd,he,add_zero,Nat.sub_zero,zero w.model,
    one w.model w.hp,two w.model w.hp,zero_add,ht,hz]
  norm_num [s1,s2,s3,s5,right,detOne]

theorem opp_eq (n : ℕ) (hn : 1 ≤ n) (hb : w.base = true) (hu : w.start = false) :
    determinant w n =
      let p := w.a+w.b
      let N := n-1
      opposite p N (N-p:ℕ) (N-2*p:ℕ) (N-3*p:ℕ) w.z := by
  have hr : w.model.rowShift = 1 := by simp [Family.model,hb,hu]
  have hd : w.model.degreeShift = 0 := by simp [Family.model,hb,hu]
  have he : w.offset = 1 := by simp [Family.offset,hb,hu]
  have ht : w.model.boundary = 1 := by simp [Family.model,hb,hu]
  have hz : w.model.z = w.z := rfl
  norm_num [determinant,words w n _ hn,hr,hd,he,one w.model w.hp,two w.model w.hp,
    three w.model w.hp,ht,hz,shift_zero,s1,s2,s3,s4,s5,opposite]

end Patterns.Weighted.SingleScore
