import WheelStep
import WheelExtra10
import WheelExtra12
import WidthRange

/-! Complete attainment theorem on the minimum outer layer. -/
namespace Hex.Honey
open Finset WheelLine
variable {k j h e : ℕ}

theorem no_center (hk : 1 ≤ k) (e : ℕ) : InnerRealizes k (H k+e) 0 := by
  by_cases a : k=1
  · subst k;exact band_none e
  obtain ⟨P,w⟩ : ∃ P, OpenEnd P (H k) k := by
    rw [formula]
    by_cases b : k=2
    · subst k;exact ⟨_,thirteen⟩
    obtain ⟨P,r⟩ := build_exact k (by omega)
    exact ⟨_,r.beginning⟩
  have s : EndPatch P (H k+0) k 0 0 :=
    ⟨w.disk.flat,w.pm,Centers.zero _,w.low,w.at0,w.pairs⟩
  exact s.thick (Nat.zero_le _)

theorem extra_ten : Finished (H 10+2) 10 2 := by
  rw [formula]
  exact ⟨_,_,Extra10.complete⟩

theorem extra_twelve : Finished (H 12+2) 12 2 := by
  rw [formula]
  exact ⟨_,_,Extra12.complete⟩

theorem inner_interval (hk : 1 ≤ k) (l : j ≤ e) (a : j ≤ innerLimit k) :
    InnerRealizes k (H k+e) j := by
  rcases innerLimit_iff.mp a with rfl|b|⟨rfl,t⟩
  · exact no_center hk e
  · by_cases y : j=0
    · subst j;exact no_center hk e
    obtain ⟨_,_,z⟩ := regular (Nat.pos_of_ne_zero y) b
    exact z.thick l
  rcases t with rfl|rfl
  · obtain ⟨_,_,z⟩ := extra_ten
    exact z.thick l
  obtain ⟨_,_,z⟩ := extra_twelve
  exact z.thick l

theorem outer_exact (hk : 1 ≤ k) (j : ℕ) :
    (∃ A : Finset Pt, Hexagonal A ∧ HasPerfect A ∧ forcing A=k ∧
       (outerLayer A).card=H k ∧ (enclosed A A).card=j) ↔ j ≤ innerLimit k := by
  constructor
  · rintro ⟨A,b,m,e,w,rfl⟩
    exact inner_cap_bound hk b m e w
  intro y
  obtain ⟨A,b,m,e,z,c⟩ := inner_interval hk le_rfl y
  have d : (enclosed A A).card+(outerLayer A).card=A.card :=
    card_filter_add_card_filter_not (s:=A) (Wrapped A)
  exact ⟨A,b,m,e,by omega,c⟩

theorem outer_sizes (hk : 1 ≤ k) (h : ℕ) :
    (∃ A : Finset Pt, Hexagonal A ∧ HasPerfect A ∧ forcing A=k ∧
       (outerLayer A).card=H k ∧ A.card=h) ↔ H k ≤ h ∧ h ≤ H k+innerLimit k := by
  constructor
  · rintro ⟨A,b,m,e,w,rfl⟩
    have l := inner_cap_bound hk b m e w
    have d : (enclosed A A).card+(outerLayer A).card=A.card :=
      card_filter_add_card_filter_not (s:=A) (Wrapped A)
    omega
  rintro ⟨s,t⟩
  obtain ⟨A,b,m,e,w,c⟩ := (outer_exact hk (h-H k)).mpr (by omega)
  have d : (enclosed A A).card+(outerLayer A).card=A.card :=
    card_filter_add_card_filter_not (s:=A) (Wrapped A)
  exact ⟨A,b,m,e,w,by omega⟩

theorem near_minimum (hk : 1 ≤ k) (a : e ≤ innerLimit k+1) (j : ℕ) :
    InnerRealizes k (H k+e) j ↔ j ≤ min e (innerLimit k) := by
  refine ⟨?_,fun s => inner_interval hk (le_min_iff.mp s).1 (le_min_iff.mp s).2⟩
  rintro ⟨A,b,m,u,v,g⟩
  have w := outer_bound b m
  rw [u] at w
  have d : (enclosed A A).card+(outerLayer A).card=A.card :=
    card_filter_add_card_filter_not (s:=A) (Wrapped A)
  by_cases z : (outerLayer A).card=H k
  · have := inner_cap_bound hk b m u z
    omega
  omega

end Hex.Honey
