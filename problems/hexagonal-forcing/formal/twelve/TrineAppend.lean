import StepTile
/-! A patch can be extended while fixing its original coordinates.
Any legal state extends by a constant on all newly attached vertices,
and this constant reappears at the new exit. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {P Q R : Patch} {h k u l n : ℕ} {o p q : Pt} {G : V → Prop}

structure RightExtension (P : Patch) (o : Pt) (Q : Patch) (p : Pt) : Prop where
  moves : o.1 ≤ p.1
  cells : ∀ z, P.C z → Q.C z
  old : ∀ z : Pt, Q.C z → z.1≤o.1 → P.C z
  restrict : ∀ f, Legal Q f → Legal P f
  extend : ∀ f, Legal P f → ∃ g, Legal Q g ∧ g (B p)=f (B o) ∧
    (∀ v, Live P.C v → g v=f v) ∧ (∀ v, Live Q.C v → ¬Live P.C v → g v=f (B o))

theorem RightExtension.refl : RightExtension P o P o :=
  ⟨le_rfl,fun _ => id,fun _ a _ => a,fun _ => id,
    fun f a => ⟨f,a,rfl,fun _ _ => rfl,fun _ e j => (j e).elim⟩⟩

theorem RightExtension.live (a : RightExtension P o Q p) {v : V}
    (b : Live P.C v) : Live Q.C v := by
  obtain ⟨i,j,⟨z,r,d,e,l⟩,t⟩ := b
  exact ⟨i,j,⟨z,a.cells z r,d,e,l⟩,t⟩

theorem RightExtension.trans (a : RightExtension P o Q p)
    (b : RightExtension Q p R q) : RightExtension P o R q := by
  refine ⟨a.moves.trans b.moves,fun z e => b.cells z (a.cells z e),
    fun z e t => a.old z (b.old z e (t.trans a.moves)) t,
    fun f e => a.restrict f (b.restrict f e),?_⟩
  intro f e
  obtain ⟨g,c,t,v,w⟩ := a.extend f e
  obtain ⟨j,d,r,y,z⟩ := b.extend g c
  refine ⟨j,d,r.trans t,fun x m => (y x (a.live m)).trans (v x m),?_⟩
  intro x m h
  by_cases u : Live Q.C x
  · exact (y x u).trans (w x u h)
  exact (z x m u).trans t

theorem Required.translate (a : Required Q l p G) (o : Pt) :
    Required (relocate o Q) l (p+o) (G ∘ move (-o)) := by
  intro f b S small
  obtain ⟨g,c,e,⟨v,m,ne⟩,z,w⟩ := a _ ((shift_legal o _).mp b) (S.image (move (-o)))
    (card_image_le.trans_lt small)
  refine ⟨g ∘ move (-o),(shift_legal o _).mpr ?_,?_,⟨move o v,(live_shift o _).mpr m,?_⟩,?_,?_⟩
  · simpa [Function.comp_def] using c
  · intro v n d
    simpa only [Function.comp_apply,move_back] using
      e _ (mem_image_of_mem _ n) (shifted_live o d)
  · simpa only [Function.comp_apply,move_cancel] using ne
  · change g (move (-o) (move o (B p)))=true → f (move o (B p))=true
    rw [move_cancel]
    exact z
  intro x k
  simpa only [Function.comp_apply,move_back] using w _ k

theorem Reset.translate (a : Reset Q 0 p G) (o : Pt) :
    Reset (relocate o Q) o (p+o) (G ∘ move (-o)) := by
  refine ⟨by simpa [move,Function.comp_def,B] using a.1,?_⟩
  intro f b
  obtain ⟨g,c,e,z,w⟩ := a.2 _ ((shift_legal o _).mp b)
  refine ⟨g ∘ move (-o),(shift_legal o _).mpr ?_,?_,?_,?_⟩
  · simpa [Function.comp_def] using c
  · simpa [move,Function.comp_def,B] using e
  · change g (move (-o) (move o (B p)))=true → f (move o (B p))=true
    rw [move_cancel]
    exact z
  intro x k
  simpa only [Function.comp_apply,move_back] using w _ k

theorem FirstTile.append_right (a : FirstTile h k P o) (b : StepTile u l Q G p) :
    ∃ R q, FirstTile (h+u) (k+l) R q ∧ RightExtension P o R q := by
  let T := relocate o Q
  have f := shift_perfect o b.perfect
  have left : lineStart T.C o := by
    constructor
    · simpa [T,relocate,shift] using b.first.1
    intro z m
    obtain ⟨x,y⟩ := b.first.2 (z-o) m
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero] at x y
    omega
  have i : T.M o o := by simpa [T,relocate] using b.input
  have j : T.M (p+o) (p+o) := by simpa [T,relocate] using b.output
  have gap := b.pos
  have seam : Seam P T o := ⟨a.last,left,a.paired,i⟩
  have last : lineEnd (paste P T).C (p+o) := by
    refine ⟨Or.inr (by simpa [T,relocate,shift] using b.last.1),?_⟩
    rintro z (x|x)
    · have := (a.last.2 z x).1
      simp only [Prod.fst_add,Prod.snd_add]
      omega
    obtain ⟨v,w⟩ := b.last.2 (z-o) x
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at v w ⊢
    omega
  exact ⟨paste P T,p+o,⟨Disk.join a.disk (b.disk.translate o) o a.last left,
    seam.perfect a.perfect f,required_paste a.need (b.need.translate o) (b.reset.translate o)
      a.perfect f seam j,last,Or.inr j⟩,⟨by simp only [Prod.fst_add];omega,
    fun _ => Or.inl,by
      rintro z (v|v) u
      · exact v
      have := (left.2 z v).1
      omega,fun _ e => (legal_paste.mp e).1,by
      intro g e
      obtain ⟨x,r,v,w⟩ := combine a.perfect f seam e (legal_const T (g (B o))) rfl
      exact ⟨x,r,w _ (black (f.adjacent _ _ j)),v,
        fun t m n => w t ((live_union.mp m).resolve_left n)⟩⟩⟩

end Hex.Honey
