import PairBlock
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Screening.Pairs
open Finset Equiv
variable {α : Type} [LinearOrder α] [Fintype α] {F : Fam α} {C : Finset α → Finset α}
variable {k n : ℕ} {e g : Finset α} {π : Perm α} {p q : Triple α}

theorem defectH (pm : p ∈ defects F C) :
    p.1 ∈ F ∧ p.2.1 ∈ p.1 ∧ p.2.2 ∈ C p.1 ∧ rep p.1 p.2.1 p.2.2 ∉ F :=
  (mem_filter.mp pm).2

theorem Hit.time (pm : p ∈ defects F C) (qm : q ∈ defects F C)
    (hp : Hit F C p π) (hq : Hit F C q π) :
    p.2.1 = q.2.1 := by
  obtain ⟨x,xm,le⟩ := hp.first q.1 (defectH qm).1
  obtain ⟨y,ym,ge⟩ := hq.first p.1 (defectH pm).1
  exact π.injective <| le_antisymm (le.trans (hq.latest x xm)) (ge.trans (hp.latest y ym))

theorem Hit.edgeEq (pm : p ∈ defects F C) (qm : q ∈ defects F C)
    (hp : Hit F C p π) (hq : Hit F C q π) (e : p.1 = q.1) : p = q := by
  have t := hp.time pm qm hq
  have m : p.2.2 ∈ C q.1 := e ▸ (defectH pm).2.2.1
  have l := hp.early.le
  rw [t] at l
  exact Prod.ext e (Prod.ext t (hq.only p.2.2 m l))

theorem Sys.contains (s : Sys F C k n) (pm : p ∈ defects F C) (qm : q ∈ defects F C)
    (hp : Hit F C p π) (hq : Hit F C q π) (diff : p ≠ q) : p.2.2 ∈ q.1 := by
  obtain ⟨z,zm,zc⟩ := s.meet p.1 (defectH pm).1 q.1 (defectH qm).1
    (fun e => diff (hp.edgeEq pm qm hq e))
  have l := hq.latest z zm
  rw [← hp.time pm qm hq] at l
  rw [← hp.only z zc l]
  exact zm


theorem Sys.multiplicity (s : Sys F C k n) (π : Perm α)
    (I : Finset (Triple α))
    (hs : ∀ p ∈ I, p ∈ defects F C ∧ Hit F C p π) : I.card ≤ k := by
  classical
  rcases I.eq_empty_or_nonempty with rfl|⟨r,rm⟩
  · simp
  obtain ⟨rd,hr⟩ := hs r rm
  let code (z : Triple α) := if z = r then z.2.1 else z.2.2
  rw [← s.size r.1 (defectH rd).1]
  refine card_le_card_of_injOn code ?_ ?_
  · intro z zm
    dsimp [code]
    obtain ⟨zd,hz⟩ := hs _ zm
    split
    · next h => subst z; exact (defectH rd).2.1
    · next h => exact s.contains zd rd hz hr h
  · intro p pm q qm eq
    obtain ⟨pd,hp⟩ := hs _ pm
    obtain ⟨qd,hq⟩ := hs _ qm
    change code p = code q at eq
    dsimp [code] at eq
    have ty := hp.time pd qd hq
    split_ifs at eq with a b c
    · exact a.trans b.symm
    · exact (hq.early.ne (congrArg π (eq.symm.trans ty))).elim
    · exact (hp.early.ne (congrArg π (eq.trans ty.symm))).elim
    · by_contra ne
      have m := s.contains pd qd hp hq ne
      rw [eq] at m
      exact disjoint_left.mp (s.sep _ (defectH qd).1) m (defectH qd).2.2.1


noncomputable def used (F : Fam α) (C : Finset α → Finset α) :=
  F.biUnion fun e => goods e (e ∪ C e)

theorem Sys.noGood (s : Sys F C k n) (hp : Hit F C p π) (pm : p ∈ defects F C) :
    π ∉ used F C := by
  intro h
  obtain ⟨g,gm,pg⟩ := mem_biUnion.mp h
  have f : First π g (g ∪ C g) := mem_tests.mp pg
  obtain ⟨em,ym,xm,_⟩ := defectH pm
  by_cases e : g = p.1
  · subst g
    exact lt_asymm hp.early (f _ ym _ (mem_union_right _ xm)
      fun a => disjoint_left.mp (s.sep _ em) a xm)
  obtain ⟨w,wm,wc⟩ := s.meet g gm _ em e
  obtain ⟨z,zm,zl⟩ := hp.first _ gm
  have t := f _ zm _ (mem_union_right _ wc)
    fun a => disjoint_left.mp (s.sep _ gm) a wc
  exact (not_lt.mpr ((hp.latest w wm).trans zl)) t

theorem Sys.countUsed (s : Sys F C k n) :
    (used F C).card = ∑ e ∈ F, (goods e (e ∪ C e)).card := by
  apply card_biUnion
  intro e em g gm ne
  obtain ⟨w,wm,wc⟩ := s.meet e em g gm ne
  obtain ⟨z,zm,zc⟩ := s.meet g gm e em (Ne.symm ne)
  refine disjoint_left.mpr ?_
  intro π u v
  have pe : First π e (e ∪ C e) := mem_tests.mp u
  have pg : First π g (g ∪ C g) := mem_tests.mp v
  exact lt_asymm
    (pe _ zm _ (mem_union_right _ wc) fun a => disjoint_left.mp (s.sep _ em) a wc)
    (pg _ wm _ (mem_union_right _ zc) fun a => disjoint_left.mp (s.sep _ gm) a zc)


noncomputable def missing (F : Fam α) (C : Finset α → Finset α) :=
  univ \ used F C

theorem Sys.loss (s : Sys F C k n) :
    (defects F C).card * Fintype.card (Perm α) ≤
      lossK k * n^(k+1) * (missing F C).card := by
  classical
  let D := defects F C
  let T := missing F C
  let K := ((2^k+1)^(k+1) * (k+1)) * n^(k+1)
  have sub : ∀ p ∈ D, tests (Hit F C p) ⊆ T :=
    fun _ m _ h => mem_sdiff.mpr ⟨mem_univ _,s.noGood (mem_tests.mp h) m⟩
  have H : ∑ p ∈ D, (tests (Hit F C p)).card ≤ T.card * k := by
    calc
      _ = ∑ p ∈ D, ∑ π ∈ T, if Hit F C p π then (1:ℕ) else 0 := by
          refine sum_congr rfl fun p pm => ?_
          have eq : T.filter (Hit F C p) = tests (Hit F C p) := by
            ext π
            exact ⟨fun w => mem_tests.mpr (mem_filter.mp w).2,fun w =>
              mem_filter.mpr ⟨sub p pm w,mem_tests.mp w⟩⟩
          rw [←sum_filter,eq];simp
      _ ≤ ∑ _ ∈ T, k := by
          rw [sum_comm]
          refine sum_le_sum fun π _ => ?_
          rw [←sum_filter]
          simpa using s.multiplicity π (D.filter (fun p => Hit F C p π))
            (fun _ h => mem_filter.mp h)
      _ = _ := by simp
  calc
    _ = ∑ _ ∈ D, Fintype.card (Perm α) := by simp [D]
    _ ≤ ∑ p ∈ D, K * (tests (Hit F C p)).card := by
      refine sum_le_sum fun p m => ?_
      obtain ⟨em,ym,xm,bad⟩ := defectH m
      exact s.hitMany em ym xm bad
    _ = K * ∑ p ∈ D, (tests (Hit F C p)).card := by rw [mul_sum]
    _ ≤ K * (T.card*k) := Nat.mul_le_mul_left _ H
    _ = _ := by unfold K T lossK;ac_rfl

end Screening.Pairs
