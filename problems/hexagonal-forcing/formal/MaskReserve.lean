import CountOnly
import QuietSets

/-! Quiet rows are in bijection with the upsets of the induced suborder
left after deleting the prescribed ends. Additional deletions can only
decrease this count. -/
namespace Hex
open Finset Frontier
open scoped Classical
set_option autoImplicit false

theorem Frontier.choices_mono {β : Type} {r : β → β → Prop}
    {A B : Finset β} (o : OrderLaw r) (s : A ⊆ B) :
    (choices r A).card ≤ (choices r B).card := by
  let lift := fun I : Finset β => B.filter fun y => ∃ x ∈ I, r x y
  have back {I} (g : I ∈ choices r A) : lift I ∩ A=I := by
    ext y
    rw [mem_inter]
    unfold lift
    rw [mem_filter]
    constructor
    · rintro ⟨⟨_,x,h,e⟩,b⟩
      exact (in_choices.mp g).2 x h y b e
    intro h
    have b := (in_choices.mp g).1 h
    exact ⟨⟨s b,y,h,o.refl _⟩,b⟩
  apply card_le_card_of_injOn lift
  · intro I _
    apply in_choices.mpr
    refine ⟨filter_subset ..,?_⟩
    intro x a y b t
    obtain ⟨_,u,h,e⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨b,u,h,o.trans _ _ _ e t⟩
  intro I g J h e
  exact (back g).symm.trans ((congrArg (· ∩ A) e).trans (back h))

namespace Honey.World.Key
variable {D : World} {i : D.Area} {β : Type} [Fintype β] {r : β → β → Prop}
  {c : Bool} (K : D.Key i r c) {W : Finset D.Gate}

noncomputable def space (W : Finset D.Gate) := univ \ W.image (fun t => (K.flag t).1)

theorem in_space {x} : x ∈ K.space W ↔ ∀ t ∈ W, (K.flag t).1 ≠ x := by
  simp [space]

noncomputable def padEnds (W : Finset D.Gate) (I : Finset β) : β → Bool :=
  fun x => decide (x ∈ I ∨ ∃ t ∈ W, (K.flag t).1=x ∧ (K.flag t).2=false)

theorem pad_inside {x} (h : x ∈ K.space W) (I) : K.padEnds W I x=true ↔ x ∈ I := by
  rw [padEnds,decide_eq_true_eq]
  exact ⟨fun p => p.resolve_right (fun ⟨t,m,e,_⟩ => K.in_space.mp h t m e),Or.inl⟩

theorem pad_mark (w : W ⊆ D.joint i) {I : Finset β} (g : I ⊆ K.space W)
    {t} (p : t ∈ W) : ¬Lit (K.padEnds W I) (K.flag t) := by
  have a : (K.flag t).1 ∉ I := fun h => K.in_space.mp (g h) t p rfl
  unfold Lit
  cases d : (K.flag t).2
  · have e : K.padEnds W I (K.flag t).1=true :=
      decide_eq_true (Or.inr ⟨t,p,rfl,d⟩)
    simp [e]
  rw [padEnds,decide_eq_true_eq]
  rintro (v|⟨u,n,z,b⟩)
  · exact a v
  have m : u=t := K.flag_inj (w n) (w p) z
  subst u
  exact Bool.false_ne_true (b.symm.trans d)

theorem pad_ok (a : D.Separated) (w : W ⊆ D.joint i)
    {I : Finset β} (g : Closed r (K.space W) I) :
    OrderStates r (K.padEnds W I) := by
  intro x y e z
  by_cases n : y=x
  · rwa [n]
  rw [padEnds,decide_eq_true_eq] at z ⊢
  rcases z with h|⟨t,m,b,l⟩
  · by_cases q : y ∈ K.space W
    · exact Or.inl (g.2 x h y q e)
    rw [in_space] at q
    push Not at q
    obtain ⟨t,m,b⟩ := q
    cases l : (K.flag t).2
    · exact Or.inr ⟨t,m,b,l⟩
    have p := K.flag_end a (D.at_joint.mp (w m)).1 x
    simp only [l,if_true,b] at p
    exact (n (p e).symm).elim
  have p := K.flag_end a (D.at_joint.mp (w m)).1 y
  simp only [l,Bool.false_eq_true,if_false,b] at p
  exact (n (p e)).elim

theorem reserve_exact (a : D.Separated) (w : W ⊆ D.joint i) :
    (D.reserve i W).card=(choices r (K.space W)).card := by
  symm
  apply card_bij (fun I _ => K.row (K.padEnds W I))
  · intro I h
    refine mem_filter.mpr ⟨K.row_ok (K.pad_ok a w (in_choices.mp h)),?_⟩
    intro t m v
    exact K.pad_mark w (in_choices.mp h).1 m ((K.row_lit (w m)).mp v)
  · intro I h J g e
    have p := K.row_inj e
    ext x
    by_cases q : x ∈ K.space W
    · rw [← K.pad_inside q,← K.pad_inside q,p]
    exact iff_of_false (fun m => q ((in_choices.mp h).1 m)) (fun m => q ((in_choices.mp g).1 m))
  intro s b
  obtain ⟨d,e⟩ := mem_filter.mp b
  obtain ⟨f,g,rfl⟩ := K.row_full d
  let I := (K.space W).filter fun x => f x=true
  have u : Closed r (K.space W) I :=
    ⟨filter_subset ..,fun x h y m v => mem_filter.mpr ⟨m,g x y v (mem_filter.mp h).2⟩⟩
  refine ⟨I,in_choices.mpr u,congrArg K.row ?_⟩
  funext x
  by_cases q : x ∈ K.space W
  · apply Bool.eq_iff_iff.mpr
    rw [K.pad_inside q]
    exact (mem_filter.trans (and_iff_right q))
  rw [in_space] at q
  push Not at q
  obtain ⟨t,m,rfl⟩ := q
  have j := K.pad_mark w u.1 m
  have p : ¬Lit f (K.flag t) := fun y => e t m ((K.row_lit (w m)).mpr y)
  exact (show ∀ a b c : Bool, a ≠ c → b ≠ c → a=b by decide) _ _ _ j p

end Honey.World.Key
end Hex
