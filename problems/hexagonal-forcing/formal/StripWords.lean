import ColumnSum
import SurplusWords

/-! A finite geometric dictionary, separated from the arguments for
words of arbitrary length. -/
namespace Hex.Honey.Series
open Finset

structure Alphabet where
  first : Initial → Plate
  step : Letter → Plate

structure Certified (D : Alphabet) : Prop where
  initial : ∀ i, Seed (D.first i) i.1.val
  inductiveStep : ∀ i, Segment (D.step i) i.1.val
  initials : ∀ i j, stamp (D.first i).body=stamp (D.first j).body → i=j
  letters : ∀ i j, i ≠ j → (D.step i).tag.split (D.step j).tag
  mirrors : ∀ i j, (D.step i).tag.skew (D.step j).tag

theorem certify (D : Alphabet) (a : Initial → ℕ) (b : Letter → Label)
    (init : ∀ i, Seed (D.first i) i.1.val ∧ stamp (D.first i).body=a i)
    (step : ∀ i, Segment (D.step i) i.1.val ∧ (D.step i).tag=b i)
    (unique : ∀ r i s j, a (r,i)=a (s,j) → (r,i)=(s,j))
    (distinct : ∀ r i s j, ((r,i) ≠ (s,j) → (b (r,i)).split (b (s,j))) ∧
      (b (r,i)).skew (b (s,j))) : Certified D := by
  refine ⟨fun i => (init i).1,fun i => (step i).1,?_,?_,?_⟩
  · rintro ⟨r,i⟩ ⟨s,j⟩
    rw [(init _).2,(init _).2]
    exact unique r i s j
  · rintro ⟨r,i⟩ ⟨s,j⟩
    rw [(step _).2,(step _).2]
    exact (distinct r i s j).1
  rintro ⟨r,i⟩ ⟨s,j⟩
  rw [(step _).2,(step _).2]
  exact (distinct r i s j).2

theorem consCases {n : ℕ} {P : Fin (n+1) → Prop}
    (a : P 0) (b : ∀ j : Fin n, P j.succ) : ∀ i, P i := Fin.cases a b

theorem exhausted {P : Fin 0 → Prop} : ∀ i, P i := fun i => Fin.elim0 i

def Alphabet.draw (D : Alphabet) : Word → Finset Pt
  | .start a => (D.first a).body
  | .put b w => (D.step b).put (D.draw w)

def Alphabet.span (D : Alphabet) : Word → ℤ
  | .start a => (D.first a).w
  | .put b w => D.span w + (D.step b).w

def Alphabet.drop (D : Alphabet) : Word → ℤ
  | .start a => (D.first a).d
  | .put b w => D.drop w + (D.step b).d

def Alphabet.floor (D : Alphabet) : Word → ℤ
  | .start a => (D.first a).low
  | .put b _ => (D.step b).low

namespace Certified
variable {D : Alphabet} (f : Certified D)

include f in
theorem placement (W : Word) : Framed (D.draw W) (D.span W) (D.drop W) (D.floor W) ∧
    (W.size:ℤ)+1 ≤ D.drop W ∧ (0 < W.weight → (W.size:ℤ)+2 ≤ D.drop W) ∧
    3+4*(W.size:ℤ) ≤ D.span W-D.drop W := by
  induction W with
  | start a =>
    have g := (f.initial a).good
    exact ⟨g.base,g.1,g.2.1,g.2.2.1⟩
  | put b W ih =>
    obtain ⟨x,y,z,t⟩ := ih
    have g := (f.inductiveStep b).good
    refine ⟨g.more x (by omega) (by omega),?_⟩
    obtain ⟨e,k,i,_⟩ := g
    change 4 ≤ (D.step b).w-(D.step b).d at i
    rw [Word.size,Word.weight,Alphabet.drop,Alphabet.span]
    omega

include f in
theorem patch (W : Word) :
    ∃ S : Patch, S.C=areaOf (D.draw W) ∧
      FirstTile (22+35*W.size+9*W.weight) (3+4*W.size+W.weight) S 0 := by
  induction W with
  | start a =>
    simpa only [Word.size,Word.weight,Alphabet.draw,mul_zero,add_zero] using (f.initial a).cert
  | put b W ih =>
    rw [Word.size,Word.weight,Alphabet.draw,
      show 22+35*(W.size+1)+9*(W.weight+b.1.val)=22+35*W.size+9*W.weight+(35+9*b.1.val) by omega,
      show 3+4*(W.size+1)+(W.weight+b.1.val)=3+4*W.size+W.weight+(4+b.1.val) by omega]
    exact (f.inductiveStep b).add ih

include f in
theorem extremal (W : Word) (z : W.weight ≤ 3) :
    Optimal (D.draw W) (3+4*W.size+W.weight) := by
  obtain ⟨S,e,v⟩ := f.patch W
  apply v.attains e (by omega)
  rw [(main_result.2.2 _ (by omega : 3 ≤ 3+4*W.size+W.weight)).1]
  omega

include f in
theorem wide (W : Word) (n : 1 ≤ W.size) (e : 2 ≤ W.size+W.weight) :
    Long (D.draw W) (D.span W) (D.drop W) (D.floor W) := by
  obtain ⟨x,y,z,t⟩ := f.placement W
  exact ⟨x,by omega,by omega⟩

end Certified
end Hex.Honey.Series
