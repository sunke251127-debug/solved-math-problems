import Patterns.ChampionMinimum

/-!
# The six previously isolated contacts are the first on the list

The lower bound 200 puts every crossing in the range of the
strict comparison. For P=5 the selected contact comes before
the first switch.
-/

noncomputable section
namespace Patterns.Weighted.Champion
open Axis Joint Permanent

variable {P K : ℕ} {t : ℝ} {c : Center}

def seed (P K : ℕ) := if P=5 then 5 else K

structure Root (P K : ℕ) (t : ℝ) : Prop where
  lower : 200 ≤ t
  upper : P=5 → t<r
  witness : ∃ c : Center, Position P (seed P K) c ∧ Slope.Crossing P K c t

theorem root (h : Slope.Exceptional P K) : ∃ t, Root P K t := by
  rcases h with (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩)
  · obtain ⟨t,ht,hc⟩ := Slope.root5_4
    refine ⟨t,?_,?_,Slope.word5_5,⟨rfl,rfl,rfl,rfl,rfl⟩,hc⟩
    · exact le_trans (by norm_num) ht.1.le
    intro _
    exact lt_trans ht.2 (by norm_num [r])
  · obtain ⟨t,ht,hc⟩ := Slope.root5_5
    refine ⟨t,?_,?_,Slope.word5_5,⟨rfl,rfl,rfl,rfl,rfl⟩,hc⟩
    · exact le_trans (by norm_num) ht.1.le
    intro _
    exact lt_trans ht.2 (by norm_num [r])
  · obtain ⟨t,ht,hc⟩ := Slope.root6_4
    refine ⟨t,?_,?_,Slope.word6_4,⟨rfl,rfl,rfl,rfl,rfl⟩,hc⟩
    · exact le_trans (by norm_num) ht.1.le
    intro h
    omega
  · obtain ⟨t,ht,hc⟩ := Slope.root6_5
    refine ⟨t,?_,?_,Slope.word6_5,⟨rfl,rfl,rfl,rfl,rfl⟩,hc⟩
    · exact le_trans (by norm_num) ht.1.le
    intro h
    omega
  · obtain ⟨t,ht,hc⟩ := Slope.root7_4
    refine ⟨t,?_,?_,Slope.word7_4,⟨rfl,rfl,rfl,rfl,rfl⟩,hc⟩
    · exact le_trans (by norm_num) ht.1.le
    intro h
    omega
  · obtain ⟨t,ht,hc⟩ := Slope.root7_6
    refine ⟨t,?_,?_,Slope.word7_6,⟨rfl,rfl,rfl,rfl,rfl⟩,hc⟩
    · exact le_trans (by norm_num) ht.1.le
    intro h
    omega

theorem Root.active (h : Root P K t) (J k : ℕ) : Active P K J t k ↔ k=seed P K := by
  by_cases hp : P=5
  · have hr := h.upper hp
    have hs := hr.trans ordered.2
    simp [Active,seed,hp,hr.le,hr.not_ge,hs.not_ge]
  rw [Active,seed,if_neg hp,if_neg hp]

theorem Root.minimum (h : Root P K t) (hs : Slope.Exceptional P K) (hc : Listed P K c) :
    reference P K t ≤ c.gap t := by
  obtain ⟨v,hv,he⟩ := h.witness
  have hj := (odd hs).2.trans ((bounds hs).2.1.trans (by decide : 7 ≤ 14))
  have hm : Minimum P K 14 t v := (minimum_iff hs hj h.lower).mpr
    ⟨seed P K,(h.active _ _).mpr rfl,hv⟩
  rw [← he.at_point.2.2]
  exact hm.2.2 c hc (Nat.le_of_lt_succ hc.scores.2)

theorem Root.equality (h : Root P K t) (hs : Slope.Exceptional P K) (hc : Listed P K c) :
    c.gap t = reference P K t ↔ Position P (seed P K) c := by
  have hj := (odd hs).2.trans ((bounds hs).2.1.trans (by decide : 7 ≤ 14))
  constructor
  · intro he
    have hm : Minimum P K 14 t c :=
      ⟨hc,Nat.le_of_lt_succ hc.scores.2,fun _ hd _ => he.trans_le (h.minimum hs hd)⟩
    obtain ⟨k,hk,hp⟩ := (minimum_iff hs hj h.lower).mp hm
    rw [← (h.active _ _).mp hk]
    exact hp
  intro hp
  obtain ⟨v,hv,he⟩ := h.witness
  have hm : Minimum P K 14 t c := (minimum_iff hs hj h.lower).mpr
    ⟨seed P K,(h.active _ _).mpr rfl,hp⟩
  have hu : Minimum P K 14 t v := (minimum_iff hs hj h.lower).mpr
    ⟨seed P K,(h.active _ _).mpr rfl,hv⟩
  exact le_antisymm ((hm.2.2 v hu.1 hu.2.1).trans_eq he.at_point.2.2) (h.minimum hs hc)

end Patterns.Weighted.Champion
