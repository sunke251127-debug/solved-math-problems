import Patterns.ScoreTwoForms

/-!
# The fourth kernel row and the three counts around score two

All four orientations use literal words. Only direction I needs a
tiling index of four. The s=3 term with two extra hits is retained.
-/

noncomputable section
namespace Patterns.Weighted.ScoreTwo
open First FiniteAxis SingleScore

variable {Z : ℝ} (w : Family Z) (m : Model Z) {p : ℕ}

theorem four (hp : 1 ≤ p) (s n : ℕ) :
    row m p s n 4 0 =
      shifted n (s+4) 0 - 4*shifted n (s+4) p + 6*shifted n (s+4) (2*p) -
      4*shifted n (s+4) (3*p) + shifted n (s+4) (4*p) +
      3*m.z*(shifted n (s+2) p - 2*shifted n (s+2) (2*p) + shifted n (s+2) (3*p)) +
      m.z^2*shifted n s (2*p) +
      m.boundary * (shifted n (s+3) 0 - 3*shifted n (s+3) p +
        3*shifted n (s+3) (2*p) - shifted n (s+3) (3*p) +
        2*m.z*(shifted n (s+1) p-shifted n (s+1) (2*p))) := by
  rw [step m hp s n 2 0,step m hp (s+1) n 1 0,step m hp (s+1) n 1 (0+p)]
  simp only [two m hp,one m hp,zero_add,show p+p=2*p by omega,show p+2*p=3*p by omega,
    show 2*p+p=3*p by omega,show 2*p+2*p=4*p by omega]
  ring

def comparison (n : ℕ) :=
  if w.base && !w.start then
    adjusted (↑(w.a+w.b):ℝ) w.z (w.words n 1) (w.words n 2) (w.words n 3)
  else constant (w.words n 1) (w.words n 2) (w.words n 3)

theorem formula_I (n : ℕ) (hn : 1 ≤ n) (hb : w.base = true) (hu : w.start = false) :
    comparison w n =
      let p := w.a+w.b
      let N := n-1
      dirI p N (N-p:ℕ) (N-2*p:ℕ) (N-3*p:ℕ) (N-4*p:ℕ) w.z := by
  have hr : w.model.rowShift = 1 := by simp [Family.model,hb,hu]
  have hd : w.model.degreeShift = 0 := by simp [Family.model,hb,hu]
  have he : w.offset = 1 := by simp [Family.offset,hb,hu]
  have ht : w.model.boundary = 1 := by simp [Family.model,hb,hu]
  have hz : w.model.z = w.z := rfl
  norm_num [comparison,words w n _ hn,hb,hu,hr,hd,he,two w.model w.hp,
    three w.model w.hp,four w.model w.hp,ht,hz,s1,s2,s3,s4,s5,s6,s7,
    dirI,lineDown,pairDown,tripDown,line,pair,trip]

theorem formula_II (n : ℕ) (hn : 1 ≤ n) (hb : w.base = false) (hu : w.start = true) :
    comparison w n =
      let p := w.a+w.b
      let N := n-1
      dirII N (N-p:ℕ) (N-2*p:ℕ) (N-3*p:ℕ) w.z := by
  have hr : w.model.rowShift = 0 := by simp [Family.model,hb,hu]
  have hd : w.model.degreeShift = 0 := by simp [Family.model,hb,hu]
  have he : w.offset = 1 := by simp [Family.offset,hb,hu]
  have ht : w.model.boundary = 1 := by simp [Family.model,hb,hu]
  have hz : w.model.z = w.z := rfl
  norm_num [comparison,words w n _ hn,hb,hu,hr,hd,he,one w.model w.hp,two w.model w.hp,
    three w.model w.hp,ht,hz,s1,s2,s3,s4,s5,s6,s7,
    dirII,line,pair,trip,lineUp,pairUp]

theorem formula_III (n : ℕ) (hn : 1 ≤ n) (hb : w.base = false) (hu : w.start = false) :
    comparison w n =
      let p := w.a+w.b
      let N := n
      dirIII N (N-p:ℕ) (N-2*p:ℕ) (N-3*p:ℕ) w.z := by
  have hr : w.model.rowShift = 0 := by simp [Family.model,hb,hu]
  have hd : w.model.degreeShift = 0 := by simp [Family.model,hb,hu]
  have he : w.offset = 0 := by simp [Family.offset,hb,hu]
  have ht : w.model.boundary = 0 := by simp [Family.model,hb,hu]
  have hz : w.model.z = w.z := rfl
  norm_num [comparison,words w n _ hn,hb,hu,hr,hd,he,one w.model w.hp,two w.model w.hp,
    three w.model w.hp,ht,hz,s1,s2,s3,s4,s5,s6,s7,
    dirIII,line,pair,trip]

theorem formula_IV (n : ℕ) (hn : 1 ≤ n) (hb : w.base = true) (hu : w.start = true) :
    comparison w n =
      let p := w.a+w.b
      let N := n
      dirIV N (N-p:ℕ) (N-2*p:ℕ) (N-3*p:ℕ) w.z := by
  have hr : w.model.rowShift = 0 := by simp [Family.model,hb,hu]
  have hd : w.model.degreeShift = 1 := by simp [Family.model,hb,hu]
  have he : w.offset = 0 := by simp [Family.offset,hb,hu]
  have ht : w.model.boundary = 0 := by simp [Family.model,hb,hu]
  have hz : w.model.z = w.z := rfl
  norm_num [comparison,words w n _ hn,hb,hu,hr,hd,he,one w.model w.hp,two w.model w.hp,
    three w.model w.hp,ht,hz,s1,s2,s3,s4,s5,s6,s7,
    dirIV,lineUp,pairUp,tripUp]

end Patterns.Weighted.ScoreTwo
