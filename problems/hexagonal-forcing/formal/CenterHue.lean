import GroupedCases

/-! Detect the two central hues directly in every decomposition. -/
namespace Hex.Honey
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {L : List CenterCase} {r : CenterCase} {A : Finset Pt} {n : ℕ}

def Grow.CenterCase.sameHue (r : CenterCase) := tint r.west.2 == tint r.east.2

namespace World
variable (D : World) {i j : D.Area} {t u : D.Gate}

def SameCenter := ∀ j, D.MiddleNode j →
  ∀ t ∈ D.joint j, ∀ u ∈ D.joint j, D.hue t.val=D.hue u.val

theorem unique_mid (a : D.MiddleNode i) (b : D.MiddleNode j) : i=j := by
  by_contra d
  have := (b.2.2 i a.1 d).symm.trans a.2.1
  contradiction

theorem equal_center (h : D.MiddleNode j) (x : t ∈ D.joint j) (y : u ∈ D.joint j)
    (n : t≠u) : D.SameCenter ↔ D.hue t.val=D.hue u.val := by
  refine ⟨fun p => p j h t x u y,?_⟩
  intro e i v
  have d := D.unique_mid v h
  subst i
  have sub : ({t,u} : Finset D.Gate) ⊆ D.joint j := by
    intro z m
    rcases mem_insert.mp m with rfl|g
    · exact x
    exact (mem_singleton.mp g).symm ▸ y
  have eq : D.joint j={t,u} := (eq_of_subset_of_card_le sub (by simp [h.2.1,n])).symm
  rw [eq]
  simp [e]

theorem case_hue (a : Optimal D.A 11) (b : D.Recognizes r) :
    D.SameCenter ↔ r.sameHue=true := by
  obtain ⟨j,h,t,x,u,y,n,c,F,_,w,q⟩ := b
  have z := D.optimal_compact (by decide) a j
  have l := D.shown_hue z w
  have e := D.shown_hue z q
  rw [F.shade] at l e
  rw [D.equal_center h x y n,CenterCase.sameHue,beq_iff_eq]
  exact (by decide : ∀ a b c x y : Bool, (if x then !c else c)=(!a) →
    (if y then !c else c)=(!b) → (a=b ↔ x=y)) _ _ _ _ _ l e

end World

def HueGroup (b : Bool) (A : Finset Pt) :=
  Optimal A 11 ∧ ∀ D : World, D.A=A → (D.SameCenter ↔ b=true)

namespace Grow

theorem CaseTable.hue (p : CaseTable L) (b : Bool) (A : Finset Pt) :
    FilterCases L (fun r => r.sameHue == b) A ↔ HueGroup b A := by
  constructor
  · rintro ⟨r,i,t,v⟩
    refine ⟨v.1,fun D e => ?_⟩
    subst A
    rw [D.case_hue v.1 ((p.recover i D v.1).mpr ((p.membership i).mp v)),beq_iff_eq.mp t]
  rintro ⟨a,h⟩
  obtain ⟨M,w⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,w⟩
  obtain ⟨r,i,t⟩ := p.complete D a
  exact ⟨r,i,beq_iff_eq.mpr (Bool.eq_iff_iff.mpr ((D.case_hue a t).symm.trans (h D rfl))),
    a,D,rfl,t⟩

theorem CaseTable.hue_count (p : CaseTable L) (b : Bool)
    (t : ((L.filter fun r => r.sameHue == b).map CenterCase.count).sum=n) :
    ∃ f : Fin n → Finset Pt, Represents (HueGroup b) f := by
  rw [show HueGroup b=FilterCases L (fun r => r.sameHue == b) from
    funext fun A => propext (p.hue b A).symm]
  exact p.group _ t

end Grow
end Hex.Honey
