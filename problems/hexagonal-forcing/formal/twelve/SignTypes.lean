import SignedSpectrum

/-! All threefold mirrors exchange colours, a lone reflection has just one sign, and every half-turn paired with a reflection admits both signs. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

variable {r : ℕ} {s : Bool}

theorem third_changes (hk : 3≤k) (a : Optimal A k) (t : Threefold A) : ¬AxisSign false A := by
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  obtain ⟨g,u,e⟩ := t
  let p : D.ThirdTurn := ⟨g,u,by rw [funext g.action];exact e⟩
  obtain ⟨i,n⟩ := p.central_area hk a
  rintro ⟨h,v,w,y⟩
  obtain ⟨q,rfl,_⟩ := p.reflection hk a n v y
  exact Bool.false_ne_true (w.symm.trans q.colour)

theorem one_sign (p : Has A 1 true) (u : AxisSign s A) (v : AxisSign b A) : s=b := by
  obtain ⟨g,m,l,e⟩ := u
  obtain ⟨h,n,z,t⟩ := v
  obtain ⟨x,d⟩ := card_eq_one.mp (show (angles A true).card=1 by simpa using (counts p).2)
  have a : g.turn ∈ angles A true := angle_iff.mpr ⟨g,m,rfl,e⟩
  have c : h.turn ∈ angles A true := angle_iff.mpr ⟨h,n,rfl,t⟩
  rw [d,mem_singleton] at a c
  rw [← l,← z,a,c]

theorem one_has_sign (p : Has A 1 true) : ∃ s, SingleAxis s A := by
  have m := mirror_iff.mp p
  obtain ⟨g,v,e⟩ := m.2
  exact ⟨_,m.1,g,v,rfl,e⟩

theorem multi_sign (hk : 1≤k) (a : Optimal A k) (p : Has A r true)
    (n : r≠1) (s : Bool) : AxisSign s A ↔ s=true ∨ r≠3 := by
  by_cases h : r=3
  · subst r
    have z : 3≤k := by
      have w := (spectrum hk).mp (show Occurs k 3 true from ⟨_,a,p⟩)
      simp [Allowed] at w
      omega
    have w := third_changes z a ((third_size z a).mp p.1)
    cases s
    · exact iff_of_false w (by simp)
    obtain ⟨g,v,e⟩ := p.2.mpr rfl
    have j : (!tint g.turn)=true := by
      by_contra! bad
      exact w ⟨g,v,by simpa using bad,e⟩
    exact iff_of_true ⟨g,v,j,e⟩ (.inl rfl)
  have t : Twofold A := by
    by_contra u
    have y := p.1
    rw [distinct_rotations,if_neg u] at y
    split at y <;> omega
  have y : TwoAxes A := ⟨t,p.2.mpr rfl⟩
  exact iff_of_true (y.both_signs s) (.inr h)

end PointGroup

end Hex.Honey
