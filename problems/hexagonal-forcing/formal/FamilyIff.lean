import Coded

/-! A complete congruence criterion on this six-letter family.
No test against other optimal systems is required here. -/
namespace Hex.Honey.Charge
open Finset Series Signal

theorem Mirrors.backward {A C : Finset Pt} {w d l u v t : ℤ} {b : Bool}
    (g : Mirrors A C b) (a : Framed A w d l) (c : Framed C u v t) : Backward A C w := by
  obtain ⟨z,rfl⟩ := g
  have x (p : Pt) : (turn b z p).1=z.1-p.1 := by
    cases b <;> simp [turn,spin,sub_eq_add_neg]
  have k := (c.bound _ (mem_image_of_mem (turn b z) a.first)).2.1
  obtain ⟨q,m,j⟩ := mem_image.mp c.last
  have p : (turn b z q).1=0 := congrArg Prod.fst j
  have l := (a.bound _ m).1
  rw [x] at k p
  simp only at k
  have y : ∃ F : Pose, F.map=turn b z := by
    cases b
    · exact ⟨⟨z,1,true⟩,by funext q;ext <;> simp [Pose.map,Chart.rot,turn,spin,add_comm]⟩
    exact ⟨⟨z,3,false⟩,by funext q;ext <;> simp [Pose.map,Chart.rot,turn,spin]⟩
  obtain ⟨F,e⟩ := y
  refine ⟨_,F.chart,by rw [funext F.action,e],fun p => ?_⟩
  rw [F.action,e,x]
  omega

theorem family_iff {W V : Signal 0} (h : 0<W.len) (e : W.len=V.len) :
    Congruent (basic.draw W) (basic.draw V) ↔ W=V ∨
      ∃ b, ∃ L : List Bool, L.length=W.len+1 ∧ W=coded b L ∧ V=coded b (reflectWord b L) := by
  constructor
  · intro g
    rcases basic.reversal h e g with y|⟨b,m,q⟩
    · exact .inl y
    obtain ⟨L,l,t⟩ := code_exists m
    have u : L ≠ [] := by intro d; rw [d] at l;simp at l
    have v : reflectWord b L ≠ [] := by simpa [reflectWord] using u
    have r := q.backward (basic.geometry W).1 (basic.geometry V).1
    have j := (coded_turn b L u).backward (basic.geometry _).1 (basic.geometry _).1
    have s : V.len=(coded b (reflectWord b L)).len := by
      have d := coded_len b (reflectWord b L) v
      rw [len_reflect,l] at d
      omega
    rw [← t] at j
    exact .inr ⟨b,L,l,t,basic.decode (by omega) s (r.pair j)⟩
  rintro (rfl|⟨b,L,l,rfl,rfl⟩)
  · exact Congruent.refl _
  exact (coded_turn b L (by intro y;rw [y] at l;simp at l)).congruent

end Hex.Honey.Charge
