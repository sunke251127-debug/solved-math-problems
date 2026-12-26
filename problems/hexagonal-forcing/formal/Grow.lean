import Slide
namespace Hex.Honey

structure Ready (P : Patch) (h k : ℕ) (o : Pt) : Prop where
  disk : Disk P.C h
  perfect : Perfect P
  enough : Enough P k (fun _ => True)
  need : Required P k o (fun _ => False)
  last : lineEnd P.C o
  paired : P.M o o

structure Module35 (Q : Patch) (L : V → Prop) (o : Pt) : Prop where
  disk : Disk Q.C 35
  perfect : Perfect Q
  enough : Enough Q 4 (fun f => f (B 0)=true)
  need : Required Q 4 o L
  reset : Reset Q 0 o L
  first : lineStart Q.C 0
  last : lineEnd Q.C o
  input : Q.M 0 0
  output : Q.M o o
  pos : 0 < o.1

variable {P Q : Patch} {o : Pt} {h k : ℕ} {L : V → Prop}

theorem Ready.zero (z : Ready P h k o) : Ready (relocate (-o) P) h k 0 := by
  have u : o + -o = 0 := add_neg_cancel _
  have p := shift_required (-o) z.need
  rw [u] at p
  refine ⟨z.disk.translate _,shift_perfect _ z.perfect,shift_enough _ z.enough,p,?_,?_⟩
  · constructor
    · simpa [relocate,shift] using z.last.1
    · intro a ha
      obtain ⟨h1,h2⟩ := z.last.2 _ ha
      simp only [Prod.fst_sub,Prod.fst_neg,Prod.snd_sub,Prod.snd_neg,
        Prod.fst_zero,Prod.snd_zero] at h1 h2 ⊢
      omega
  · simpa [relocate] using z.paired

theorem Ready.step (z : Ready P h k 0) (t : Module35 Q L o) :
    Ready (relocate (-o) (paste P Q)) (h+35) (k+4) 0 := by
  have seam : Seam P Q 0 := ⟨z.last,t.first,z.paired,t.input⟩
  have last : lineEnd (paste P Q).C o := by
    refine ⟨Or.inr t.last.1,?_⟩
    rintro a (ha|ha)
    · have p := (z.last.2 _ ha).1
      change a.1 ≤ (0:ℤ) at p
      have := t.pos
      omega
    · exact t.last.2 _ ha
  exact Ready.zero (P:=paste P Q) (o:=o)
    ⟨Disk.join z.disk t.disk 0 z.last t.first,seam.perfect z.perfect t.perfect,
     enough_paste z.enough t.enough z.perfect seam,
     required_paste z.need t.need t.reset z.perfect t.perfect seam t.output,
     last,Or.inr t.output⟩

theorem repeat35 (z : Ready P h k 0) (t : Module35 Q L o) (n : ℕ) :
    ∃ U, Ready U (h+35*n) (k+4*n) 0 := by
  induction n with
  | zero => exact ⟨P,by simpa using z⟩
  | succ n ih =>
    obtain ⟨U,p⟩ := ih
    rw [show h+35*(n+1)=h+35*n+35 by omega,
        show k+4*(n+1)=k+4*n+4 by omega]
    exact ⟨_,p.step t⟩
end Hex.Honey
