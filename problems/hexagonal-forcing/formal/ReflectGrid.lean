import Coupling
namespace Hex.Honey.Reflect
open Finset
variable {P Q : Patch} {i j o : Pt} {k l h r : ℕ} {C : Cells}

def tr (s : ℤ) (a : Pt) : Pt := (a.2+s,a.1+s)
def tw (s : ℤ) (a : Pt) : Pt := (a.2+s-1,a.1+s+1)
def tv (s : ℤ) (v : V) : V := if v.1 then B (tr s v.2) else W (tw s v.2)
def te (s : ℤ) (e : Seg) : Seg := (tr s e.1,tw s e.2)
def rev (s : ℤ) (P : Patch) : Patch :=
  ⟨P.C ∘ tr (-s),fun p q => P.M (tr (-s) p) (tw (-s) q)⟩

variable (s : ℤ)
@[simp] theorem tr_back (p) : tr (-s) (tr s p)=p := by ext <;> simp [tr]
@[simp] theorem tw_back (p) : tw (-s) (tw s p)=p := by ext <;> simp only [tw] <;> omega
@[simp] theorem tr_other (p) : tr s (tr (-s) p)=p := by ext <;> simp [tr]
@[simp] theorem tw_other (p) : tw s (tw (-s) p)=p := by ext <;> simp only [tw] <;> omega
@[simp] theorem tv_B (p) : tv s (B p)=B (tr s p) := rfl
@[simp] theorem tv_W (p) : tv s (W p)=W (tw s p) := rfl
@[simp] theorem tv_back (v) : tv (-s) (tv s v)=v := by
  rcases v with ⟨_|_,p⟩
  · exact (tv_W _ _).trans (congrArg W (tw_back s p))
  · exact (tv_B _ _).trans (congrArg B (tr_back s p))

@[simp] theorem tv_other (v) : tv s (tv (-s) v)=v := by
  simpa only [neg_neg] using tv_back (-s) v
theorem rev_back : rev (-s) (rev s P)=P := by
  simp [rev,Function.comp_def]
theorem tr_inj : Function.Injective (tr s) :=
  Function.LeftInverse.injective (g:=tr (-s)) (tr_back s)
theorem tv_inj : Function.Injective (tv s) :=
  Function.LeftInverse.injective (g:=tv (-s)) (tv_back s)
theorem te_inj : Function.Injective (te s) :=
  Function.LeftInverse.injective (g:=te (-s)) (by intro a;simp [te])

theorem swap_side (p : Pt) (i : I) :
    tr s p+(offsets (1-i)).1=tr s (p+(offsets i).1) ∧
    tw s (p+(offsets i).2)=tr s p+(offsets (1-i)).2 := by
  have map : ∀ j : I, (offsets (1-j)).1=tr 0 (offsets j).1 ∧
      (offsets (1-j)).2=tw 0 (offsets j).2 := by decide +kernel
  rw [(map i).1,(map i).2]
  constructor <;> ext <;> simp only [tr,tw,Prod.fst_add,Prod.snd_add] <;> omega

theorem toward {p q} (e : Edge C p q) :
    Edge (C ∘ tr (-s)) (tr s p) (tw s q) := by
  obtain ⟨a,c,i,rfl,rfl⟩ := e
  exact ⟨tr s a,by simp [c],1-i,(swap_side s a i).1.symm,(swap_side s a i).2⟩

theorem towardV {v} (e : Live C v) : Live (C ∘ tr (-s)) (tv s v) := by
  obtain ⟨p,q,h,rfl|rfl⟩ := e
  · exact black (toward s h)
  · exact white (toward s h)

theorem away {p q} (e : Edge (C ∘ tr (-s)) p q) :
    Edge C (tr (-s) p) (tw (-s) q) := by
  simpa [Function.comp_def] using toward (-s) e

theorem awayV {v} (e : Live (C ∘ tr (-s)) v) : Live C (tv (-s) v) := by
  simpa [Function.comp_def] using towardV (-s) e

theorem rev_pair {a b} (e : P.M a b) : (rev s P).M (tr s a) (tw s b) := by
  simp [rev,e]

theorem rev_perfect (p : Perfect P) : Perfect (rev s P) := by
  constructor
  · intro a b e
    simpa [rev] using toward s (p.adjacent _ _ e)
  · intro a b e
    obtain ⟨⟨r,u⟩,⟨t,w⟩⟩ := p.cover _ _ (away s e)
    exact ⟨⟨tw s r,by simp [rev,u]⟩,⟨tr s t,by simp [rev,w]⟩⟩
  · intro a b c e h
    simpa [rev] using congrArg (tw s) (p.left _ _ _ e h)
  · intro a b c e h
    exact tr_inj (-s) (p.right _ _ _ e h)

theorem rev_legal {f} (l : Legal P f) : Legal (rev s P) (f ∘ tv (-s)) :=
  ⟨fun _ _ e => l.1 _ _ (away s e),fun _ _ h => l.2 _ _ h⟩

theorem rev_need (a : Need P k) : Need (rev s P) k := by
  intro f hf S hs
  have l : Legal P (f ∘ tv s) := by simpa only [rev_back,neg_neg] using rev_legal (-s) hf
  obtain ⟨g,u,v,⟨x,y,n⟩⟩ := a _ l (S.image (tv (-s))) (card_image_le.trans_lt hs)
  refine ⟨_,rev_legal s u,?_,tv s x,towardV s y,?_⟩
  · intro w m e
    simpa using v _ (mem_image_of_mem _ m) (awayV s e)
  · simpa using n

theorem rev_white (a : WhiteFixed P k i i) :
    WhiteFixed (rev s P) k (tr s i) (tr s i) := by
  intro S hs
  obtain ⟨g,u,v,⟨x,y,n⟩,b,_⟩ := a (S.image (tv (-s))) (card_image_le.trans_lt hs)
  have h : (g ∘ tv (-s)) (B (tr s i))=false := by simp [b]
  exact ⟨_,rev_legal s u,fun _ m e => v _ (mem_image_of_mem _ m) (awayV s e),
    ⟨tv s x,towardV s y,by simpa using n⟩,h,h⟩

end Hex.Honey.Reflect
