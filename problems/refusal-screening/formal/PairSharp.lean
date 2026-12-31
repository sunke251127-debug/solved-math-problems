import PairGround
import Mathlib.Data.Fintype.EquivFin

namespace Screening.Pairs
open Finset Equiv
variable {k n H h : ℕ}

/-- Tuza's construction with fresh private points for every k-subset. -/
theorem construct (kh : k ≤ h) (hn : h ≤ n) :
    let m := h+(n-h)*h.choose k
    ∃ (F : Fam (Fin m)) (C : Finset (Fin m) → Finset (Fin m)),
      Sys F C k n ∧ (∀ e ∈ F, (C e).card = n-k) ∧
      (F.biUnion fun e => e ∪ C e).card = m := by
  classical
  let m := h+(n-h)*h.choose k
  obtain ⟨U,_,uc⟩ := exists_subset_card_eq (s:=univ (α:=Fin m)) (n:=h)
    (by simp [m])
  let F := U.powersetCard k
  have fc : F.card = h.choose k := by simp [F,uc]
  have fin : F.Nonempty := powersetCard_nonempty.mpr (by rw [uc]; exact kh)
  have eq : Fintype.card (Fin (n-h) × ↥F) ≤ (univ \ U).card := by
    rw [card_sdiff_of_subset (subset_univ U)]
    simp [fc,uc,m]
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset eq
  let P (e : Finset (Fin m)) : Finset (Fin m) :=
    if he : e ∈ F then univ.image (fun i => f (i,⟨e,he⟩)) else ∅
  have mem : ∀ e (he : e ∈ F) x, x ∈ P e ↔ ∃ i, f (i,⟨e,he⟩) = x := by
    intro e he x; simp [P,he]
  have pc : ∀ e ∈ F, (P e).card=n-h := by
    intro e he
    dsimp [P]
    rw [dif_pos he,card_image_of_injective _ (by
      intro i j u;exact congrArg Prod.fst (f.injective u))]
    simp
  have dis : ∀ e ∈ F, Disjoint U (P e) := by
    intro e he
    apply disjoint_left.mpr
    intro x xu xm
    obtain ⟨i,rfl⟩ := (mem e he x).mp xm
    exact (mem_sdiff.mp (hf ⟨_,rfl⟩)).2 xu
  have pd : ∀ e ∈ F, ∀ g ∈ F, e ≠ g → Disjoint (P e) (P g) := by
    intro e he g hg ne
    apply disjoint_left.mpr
    intro x xm xg
    obtain ⟨i,rfl⟩ := (mem e he x).mp xm
    obtain ⟨j,a⟩ := (mem g hg _).mp xg
    exact ne (congrArg Subtype.val (congrArg Prod.snd (f.injective a.symm)))
  let C (e : Finset (Fin m)) := (U \ e) ∪ P e
  have cover : ∀ e ∈ F, e ∪ C e = U ∪ P e := by
    intro e em
    have ss := (mem_powersetCard.mp em).1
    dsimp [C]
    rw [←union_assoc,union_sdiff_of_subset ss]
  refine ⟨F,C,⟨fun e em => (mem_powersetCard.mp em).2,?_,?_,?_⟩,?_,?_⟩
  · intro e he
    have ss := (mem_powersetCard.mp he).1
    exact disjoint_left.mpr fun x xm yw => (mem_union.mp yw).elim
      (fun q => (mem_sdiff.mp q).2 xm) (fun q => (disjoint_left.mp (dis e he)) (ss xm) q)
  · intro e he g hg ne
    obtain ⟨x,xg,xn⟩ := differ ((mem_powersetCard.mp hg).2.trans
      (mem_powersetCard.mp he).2.symm) (Ne.symm ne)
    exact ⟨x,xg,mem_union_left _ (mem_sdiff.mpr ⟨(mem_powersetCard.mp hg).1 xg,xn⟩)⟩
  · intro e he
    rw [cover e he,card_union_of_disjoint (dis e he),pc e he,uc]; omega
  · intro e he
    obtain ⟨ss,cc⟩ := mem_powersetCard.mp he
    have ds : Disjoint (U \ e) (P e) := (dis e he).mono_left sdiff_subset
    dsimp [C]
    rw [card_union_of_disjoint ds,pc e he,card_sdiff_of_subset ss,cc,uc];omega
  · have tot : (F.biUnion fun e => e ∪ C e) = U ∪ F.biUnion P := by
      ext x;constructor
      · intro xm
        obtain ⟨e,em,xx⟩ := mem_biUnion.mp xm
        rw [cover _ em] at xx
        exact (mem_union.mp xx).elim (mem_union_left _) (fun t =>
          mem_union_right _ (mem_biUnion.mpr ⟨e,em,t⟩))
      · intro xm
        rcases mem_union.mp xm with xu|xp
        · obtain ⟨e,em⟩ := fin
          exact mem_biUnion.mpr ⟨e,em,by rw [cover _ em]; exact mem_union_left _ xu⟩
        · obtain ⟨e,em,px⟩ := mem_biUnion.mp xp
          exact mem_biUnion.mpr ⟨e,em,by rw [cover _ em]; exact mem_union_right _ px⟩
    have du : Disjoint U (F.biUnion P) := by
      apply disjoint_left.mpr
      intro x xu xx
      obtain ⟨e,em,px⟩ := mem_biUnion.mp xx
      exact disjoint_left.mp (dis e em) xu px
    rw [tot,card_union_of_disjoint du,uc,card_biUnion
      (show (F : Set (Finset (Fin m))).PairwiseDisjoint P from
        fun e em g gm ne => pd e em g gm ne)]
    rw [sum_congr rfl pc,sum_const,Nat.nsmul_eq_mul,fc,mul_comm (h.choose k)]
end Screening.Pairs
