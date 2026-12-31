import CutBundle
import CutCore

/-! A congruence of certified assemblies sends their cores and individual branches to one another. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Pendants
variable {A B K S T U V X Y : Finset Pt} {p q r x y z : Pt} {c : Bool} {F : Chart c}
variable {w : Pt → ℕ} {H : ℕ → Prop} {π : Pt → Pt}
variable {R : Finset Pt} {L : Pt → Finset Pt}

theorem Bundle.fold (a : Bundle A K R L w) : Spread A K (retract R L) w := by
  refine ⟨a.sub,a.linked,fun _ => a.onto,fun _ => a.home,?_,?_,?_⟩
  · intro p i
    by_cases t : p ∈ R
    · rw [a.with_leg t]
      have h := a.leg p t
      obtain ⟨x,j,_,_,_,d,_⟩ := h.mouth
      exact h.linked.add j d.symm
    rw [a.bare i t]
    intro P _ x j f y k
    rw [mem_singleton.mp j] at f
    rwa [mem_singleton.mp k]
  · intro p i
    by_cases t : p ∈ R
    · rw [a.with_leg t,card_insert_of_notMem (a.leg p t).omitP]
      exact a.mass p t
    rw [a.bare i t,card_singleton]
    exact a.zero p i t
  intro x i y j d n
  by_contra b
  obtain ⟨p,t,v⟩ := a.cover _ i b
  rw [a.hit t v] at n
  by_cases e : y ∈ L p
  · exact n (a.hit t e).symm
  have r := (a.leg p t).boundary x v y j d e
  exact n (r.symm.trans (a.home (r.symm ▸ a.pins t)).symm)

def Ready (H : ℕ → Prop) (A K R : Finset Pt) (L : Pt → Finset Pt) (w : Pt → ℕ) :=
  Bundle A K R L w ∧ SafeCore H K w ∧ (∀ m, H m → ∀ y ∈ K, m+w y<A.card) ∧
    ∀ p ∈ R, H (L p).card

theorem Ready.rigid (a : Ready H A K R L w) : Recognized H A K (retract R L) w := by
  refine ⟨a.1.fold,a.2.1,a.2.2.1,?_⟩
  intro x i n
  obtain ⟨p,v,b⟩ := a.1.cover x i n
  exact ⟨_,_,a.1.leg _ v,a.2.2.2 _ v,b⟩

theorem Bundle.read (a : Bundle A K R L w) (g : Pendant A U p)
    (m : p ∈ K) (h : Disjoint U K) : p ∈ R ∧ U=L p := by
  obtain ⟨x,i,_⟩ := g.mouth
  obtain ⟨q,j,z⟩ := a.cover x (g.sub i) (disjoint_left.mp h i)
  have u := a.leg q j
  have d := Subset.antisymm (u.enter g.linked g.sub i z (disjoint_right.mp h (a.pins j)))
    (g.enter u.linked u.sub z i (disjoint_right.mp (a.off _ j) m))
  have r := g.pin (d.symm ▸ u)
  subst q
  exact ⟨j,d⟩

theorem Ready.matches {M : Pt → Finset Pt} {v : Pt → ℕ}
    (a : Ready H A K R L w) (b : Ready H B S T M v)
    (e : B=A.image F.f) (i : p ∈ R) : F.f p ∈ T ∧ (L p).image F.f = M (F.f p) := by
  have d := (a.1.leg p i).map F
  rw [← e] at d
  apply b.1.read d
  · rw [a.rigid.rigid b.rigid e]
    exact mem_image_of_mem _ (a.1.pins i)
  exact b.rigid.avoid d (by rw [card_image_of_injective _ F.inj];exact a.2.2.2 p i)

end Pendants
end Hex.Honey
