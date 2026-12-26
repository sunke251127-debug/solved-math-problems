import Modules

namespace Hex.Modules
open Finset

variable {U J W : Type} [DecidableEq U] [DecidableEq J] [DecidableEq W]
variable {L : Link U J W} {f : Var U J W → Bool}

def changeArm (f : Var U J W → Bool) (i : U × Bool) (b : Bool) : Var U J W → Bool
  | .inr (.inl (j,x)) => if j=i then freshArm b x else f (arm j x)
  | v => f v

def changeTwig (L : Link U J W) (f : Var U J W → Bool) (j : J) (b : Bool) :
    Var U J W → Bool
  | .inr (.inr (.inl (i,x))) =>
    if i=j then freshTwig (f (core (L.atUnit j))) b x else f (twig i x)
  | v => f v

def changeSmall (L : Link U J W) (f : Var U J W → Bool) (w : W) (b : Bool) :
    Var U J W → Bool
  | .inr (.inr (.inr (j,x))) =>
    if j=w then freshSmall (f (arm (L.before w,true) .G)) b x else f (small j x)
  | v => f v

omit [DecidableEq J] [DecidableEq W] in
theorem varied_arm (hf : valid L f) (i : U × Bool) (b : Bool) :
    valid L (changeArm f i b) := by
  refine ⟨?_,hf.2.1,?_⟩
  · intro j
    by_cases eq : j=i
    · subst j
      simp [largeOK,arm,changeArm,freshArm,le]
    · simpa [arm,core,changeArm,eq] using hf.1 j
  · intro w
    obtain ⟨a,x,y,z,u,v,d,e⟩ := hf.2.2 w
    refine ⟨?_,x,y,z,u,v,?_,e⟩
    · by_cases eq : (L.before w,true)=i
      · simp [arm,changeArm,freshArm,le,eq]
      · simpa [arm,small,changeArm,eq] using a
    · by_cases eq : (L.after w,false)=i
      · simp [arm,changeArm,freshArm,le,eq]
      · simpa [arm,small,changeArm,eq] using d

omit [DecidableEq U] [DecidableEq W] in
theorem varied_twig (hf : valid L f) (j : J) (b : Bool) :
    valid L (changeTwig L f j b) := by
  refine ⟨hf.1,?_,hf.2.2⟩
  intro i
  by_cases eq : i=j
  · subst i
    cases b <;> simp [middleOK,twig,changeTwig,freshTwig,core,le]
  · simpa [twig,core,changeTwig,eq] using hf.2.1 i

omit [DecidableEq U] [DecidableEq J] in
theorem varied_small (hf : valid L f) (w : W) (b : Bool) :
    valid L (changeSmall L f w b) := by
  refine ⟨hf.1,hf.2.1,?_⟩
  intro i
  by_cases eq : i=w
  · subst i
    simpa [arm,small,changeSmall] using small_fresh (hf.2.2 w) b
  · simpa [arm,small,changeSmall,eq] using hf.2.2 i

omit [DecidableEq W] [DecidableEq J] [DecidableEq U] in
theorem alternate {A B : Type} {P : Family A} {g : A → Bool}
    (tag : A → Option B) (i : B) (new : Bool → A → Bool)
    (ok : ∀ b, P (new b))
    (locality : ∀ b v, g v ≠ new b v → tag v = some i)
    (diff : new false ≠ new true) :
    ∃ h, P h ∧ h ≠ g ∧ ∀ v, g v ≠ h v → tag v = some i := by
  by_cases he : new false = g
  · exact ⟨_,ok true,fun ht => diff (he.trans ht.symm),locality true⟩
  · exact ⟨_,ok false,he,locality false⟩

omit [DecidableEq U] [DecidableEq J] [DecidableEq W] in
theorem lower [Fintype U] [Fintype J] [Fintype W] (L : Link U J W) :
    Lower (valid L) (Fintype.card (Slot U J W)) := by
  classical
  apply pieces area
  intro g hg i
  rcases i with i | j | w
  · apply alternate area _ (changeArm g i) (varied_arm hg i)
    · intro b v
      rcases v with u|⟨x,t⟩|m
      · exact fun h => (h rfl).elim
      · by_cases he : x=i
        · subst x;exact fun _ => rfl
        · simp [changeArm,arm,he]
      · exact fun h => (h rfl).elim
    · intro h
      have hh := congrFun h (arm i .Y)
      simp [arm,changeArm,freshArm] at hh
  · apply alternate area _ (changeTwig L g j) (varied_twig hg j)
    · intro b v
      rcases v with u|x|⟨i,t⟩|m
      · exact fun h => (h rfl).elim
      · exact fun h => (h rfl).elim
      · by_cases he : i=j
        · subst i;exact fun _ => rfl
        · simp [changeTwig,twig,he]
      · exact fun h => (h rfl).elim
    · intro h
      have h1 := congrFun h (twig j false)
      have h2 := congrFun h (twig j true)
      cases he : g (core (L.atUnit j)) <;> simp [twig,changeTwig,he,freshTwig] at h1 h2
  · apply alternate area _ (changeSmall L g w) (varied_small hg w)
    · intro b v
      rcases v with u|x|j|⟨y,t⟩
      · exact fun h => (h rfl).elim
      · exact fun h => (h rfl).elim
      · exact fun h => (h rfl).elim
      · by_cases he : y=w
        · subst y;exact fun _ => rfl
        · simp [changeSmall,small,he]
    · intro h
      have h1 := congrFun h (small w .H)
      have h2 := congrFun h (small w .B)
      cases he : g (arm (L.before w,true) .G) <;>
        simp [small,changeSmall,he,freshSmall] at h1 h2

end Hex.Modules
