import StripWords
import HalfOrbit

/-! Decode the whole word, modulo at most one order reversal. -/
namespace Hex.Honey.Series
open Finset
variable {D : Alphabet} {W V R : Word}

namespace Certified
variable (f : Certified D)
include f

theorem read (n : W.size=V.size) (h : D.draw W=D.draw V) : W=V := by
  induction W generalizing V with
  | start a =>
    cases V with
    | start b =>
      have y := f.initials a b (congrArg (fun A => stamp A) h)
      rw [y]
    | put b U => simp [Word.size] at n
  | put a W ih =>
    cases V with
    | start b => simp [Word.size] at n
    | put b V =>
      have s := (f.inductiveStep a).good
      have t := (f.inductiveStep b).good
      have u := (f.placement W).1
      have v := (f.placement V).1
      have j : a=b := by_contra fun no => s.separate t u v (f.letters a b no) h
      subst b
      apply congrArg (Word.put a)
      apply ih (Nat.succ.inj n)
      ext p
      by_cases x : p.1 ≤ 0
      · rw [← s.tail (A:=D.draw W) x,← s.tail (A:=D.draw V) x]
        exact Iff.of_eq (congrArg (fun A : Finset Pt => p-(D.step a).exit ∈ A) h)
      exact iff_of_false (fun r => x (u.bound _ r).2.1) (fun r => x (v.bound _ r).2.1)

theorem no_mirror (a : 1 ≤ W.size) (b : 1 ≤ V.size) :
    D.draw V ≠ (D.draw W).image (reflectAt (D.floor W)) := by
  cases W with
  | start _ => simp [Word.size] at a
  | put i W =>
    cases V with
    | start _ => simp [Word.size] at b
    | put j V =>
      exact (f.inductiveStep i).good.oblique (f.inductiveStep j).good
        (f.placement W).1 (f.placement V).1 (f.mirrors i j)

theorem injective (a : 1 ≤ W.size) (n : W.size=V.size) (h : Parallel (D.draw W) (D.draw V)) :
    W=V := by
  apply f.read n
  exact ((h.forms (f.placement W).1 (f.placement V).1).resolve_right
    (f.no_mirror a (n ▸ a))).symm

theorem two (a : 1 ≤ W.size) (b : 2 ≤ W.size+W.weight)
    (x : W.size=V.size) (y : W.size=R.size) (s : W.weight=V.weight) (t : W.weight=R.weight)
    (m : Congruent (D.draw W) (D.draw V)) (p : Congruent (D.draw W) (D.draw R)) :
    V=W ∨ R=W ∨ V=R := by
  have d := f.wide W a b
  have e := f.wide V (by omega) (by omega)
  have g := f.wide R (by omega) (by omega)
  rcases (d.sign e m).2 with k|k
  · exact .inl (f.injective a x k).symm
  rcases (d.sign g p).2 with l|l
  · exact .inr (.inl (f.injective a y l).symm)
  exact .inr (.inr (f.injective (by omega) (x.symm.trans y) (k.pair l)))

theorem many (n r : ℕ) (a : 1 ≤ n) (b : 2 ≤ n+r) (v : r ≤ 3) :
    Grow.AtLeast (3+4*n+r) ((9*21^n*(n+r).choose n+1)/2) := by
  rw [← words_card n r v]
  apply Grow.half_family _ D.draw
  · intro W p
    obtain ⟨x,y⟩ := words_spec v p
    rw [← x,← y]
    exact f.extremal W (by omega)
  intro W p V q R u
  obtain ⟨x,y⟩ := words_spec v p
  obtain ⟨i,j⟩ := words_spec v q
  obtain ⟨k,l⟩ := words_spec v u
  exact f.two (by omega) (by omega) (x.trans i.symm) (x.trans k.symm)
    (y.trans j.symm) (y.trans l.symm)

end Certified
end Hex.Honey.Series
