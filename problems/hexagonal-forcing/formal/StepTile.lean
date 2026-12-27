import EndForce
import ShapeBank

/-! Open ends and insertable pieces for a word construction. Only
the lower estimate is needed, since H is strictly increasing. -/
namespace Hex.Honey
open Finset

structure FirstTile (h k : ℕ) (P : Patch) (o : Pt) : Prop where
  disk : Disk P.C h
  perfect : Perfect P
  need : Required P k o (fun _ => False)
  last : lineEnd P.C o
  paired : P.M o o

structure StepTile (h k : ℕ) (Q : Patch) (L : V → Prop) (o : Pt) : Prop where
  disk : Disk Q.C h
  perfect : Perfect Q
  need : Required Q k o L
  reset : Reset Q 0 o L
  first : lineStart Q.C 0
  last : lineEnd Q.C o
  input : Q.M 0 0
  output : Q.M o o
  pos : 0 < o.1

variable {P Q : Patch} {o : Pt} {h k t l : ℕ} {L : V → Prop}

theorem FirstTile.origin (z : FirstTile h k P o) : FirstTile h k (relocate (-o) P) 0 := by
  have u : o + -o = 0 := add_neg_cancel _
  have p := shift_required (-o) z.need
  rw [u] at p
  refine ⟨z.disk.translate _,shift_perfect _ z.perfect,p,?_,?_⟩
  · constructor
    · simpa [relocate,shift] using z.last.1
    · intro a ha
      obtain ⟨h1,h2⟩ := z.last.2 _ ha
      simp only [Prod.fst_sub,Prod.fst_neg,Prod.snd_sub,Prod.snd_neg,
        Prod.fst_zero,Prod.snd_zero] at h1 h2 ⊢
      omega
  simpa [relocate] using z.paired

theorem FirstTile.add_block (z : FirstTile h k P 0) (a : StepTile t l Q L o) :
    FirstTile (h+t) (k+l) (relocate (-o) (paste P Q)) 0 := by
  have seam : Seam P Q 0 := ⟨z.last,a.first,z.paired,a.input⟩
  have last : lineEnd (paste P Q).C o := by
    refine ⟨Or.inr a.last.1,?_⟩
    rintro x0 (ha|ha)
    · have p := (z.last.2 _ ha).1
      change x0.1 ≤ (0:ℤ) at p
      have := a.pos
      omega
    · exact a.last.2 _ ha
  exact FirstTile.origin (P:=paste P Q) (o:=o)
    ⟨Disk.join z.disk a.disk 0 z.last a.first,seam.perfect z.perfect a.perfect,
     required_paste z.need a.need a.reset z.perfect a.perfect seam a.output,
     last,Or.inr a.output⟩


theorem FirstTile.attains {A : Finset Pt} (z : FirstTile h k P o)
    (e : P.C=areaOf A) (p : 1 ≤ k) (b : h=H k) : Optimal A k := by
  have a : Mobile P k (B o) true := z.need
  have u : Sized P h := z.disk.flat
  obtain ⟨D,g,x,m,s,w⟩ := u.force z.perfect a.need
  have y : D=A := by ext v;exact Iff.of_eq (congrFun (g.symm.trans e) v)
  subst D
  have j := (graph_minimum (k:=forcing A) (by omega)).2 A x m rfl
  exact ⟨x,m,le_antisymm (by_contra fun u => by have := strict_H (lt_of_not_ge u);omega) w,s.trans b⟩

end Hex.Honey