import EndCert
import OuterCeiling

/-! A witness with enough centres and the sharp total cost automatically
has exactly that many centres and exactly the prescribed forcing number. -/
namespace Hex.Honey
open Finset
variable {P Q : Patch} {k l h n : ℕ} {i o : V} {c b : Bool} {u v : Pt} {D : Finset Pt}

variable {j : ℕ}

theorem Sized.named (y : Sized P h) (p : Perfect P) : ∃ M, Named P M := by
  obtain ⟨A,_,e,f⟩ := y
  rcases P with ⟨C,M⟩
  change C=_ at e
  subst C
  let D : World := ⟨A,M,f,p⟩
  exact ⟨D.pairs,D.named⟩

theorem Sized.force (x : Sized P h) (p : Perfect P) (m : Need P k) :
    ∃ A, P.C=areaOf A ∧ Hexagonal A ∧ HasPerfect A ∧ A.card=h ∧ k ≤ forcing A := by
  obtain ⟨M,w⟩ := x.named p
  obtain ⟨A,r,e,f⟩ := x
  refine ⟨A,e,flat_iff_holeFree.mp f,⟨P.M,?_⟩,r,low_meaning p w m ?_⟩
  · rw [← e]
    exact p
  rw [e]
  exact (witness_iff _ _).mpr le_rfl

theorem strict_H (w : k < h) : H k < H h := by
  rw [formula,formula]
  unfold sizeFormula
  split_ifs <;> omega

theorem EndPatch.precise (a : EndPatch P (H k+j) k j u) :
    ∃ A, P.C=areaOf A ∧ Hexagonal A ∧ HasPerfect A ∧ forcing A=k ∧
      A.card=H k+j ∧ (enclosed A A).card=j ∧ (outerLayer A).card=H k := by
  obtain ⟨A,e,v,w,s,g⟩ := a.size.force a.pm a.need
  have t := a.count
  rw [e] at t
  have l := t.lower
  have d : (enclosed A A).card+(outerLayer A).card=A.card :=
    card_filter_add_card_filter_not (s:=A) (Wrapped A)
  have b := outer_bound v w
  have h : forcing A=k :=
    le_antisymm (by_contra fun y => by have := strict_H (lt_of_not_ge y);omega) g
  rw [h] at b
  exact ⟨A,e,v,w,h,s,by omega,by omega⟩

theorem Need.slide (a : Need P k) (v : Pt) : Need (relocate v P) k := by
  intro f hf S sz
  obtain ⟨g,hg,e,⟨r,hr,d⟩⟩ := a _ ((shift_legal v _).mp hf) (S.image (move (-v)))
    (card_image_le.trans_lt sz)
  refine ⟨g ∘ move (-v),(shift_legal v _).mpr ?_,?_,move v r,(live_shift _ _).mpr hr,?_⟩
  · have eq : (g ∘ move (-v)) ∘ move v = g := by funext w;simp
    rwa [eq]
  · intro w hw a
    have z := e _ (mem_image_of_mem _ hw) (shifted_live v a)
    simpa only [Function.comp_apply,move_back] using z
  simpa only [Function.comp_apply,move_cancel] using d

theorem EndPatch.origin (x : EndPatch P h k j u) : EndPatch (relocate (-u) P) h k j 0 := by
  refine ⟨x.size.slide _,shift_perfect _ x.pm,x.count.slide _,x.need.slide _,?_,?_⟩
  · constructor
    · simpa [relocate,shift] using x.last.1
    intro a ha
    obtain ⟨h1,h2⟩ := x.last.2 _ ha
    simp only [Prod.fst_sub,Prod.fst_neg,Prod.snd_sub,Prod.snd_neg,
      Prod.fst_zero,Prod.snd_zero] at h1 h2 ⊢
    omega
  simpa [relocate] using x.pair

end Hex.Honey
