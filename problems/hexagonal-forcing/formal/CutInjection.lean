import LeafSum

/-! Changing an exposed terminal from active to inactive is an
injection. It gives a product bound across any single contact. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}
variable {S : Finset D.Area} {f g : D.Block → Bool}
set_option maxHeartbeats 1000000


noncomputable def resetEnd (t : D.Gate) (f : D.Block → Bool) :=
  fun b => if b=t.val then !D.hue t.val else f b

theorem reset_safe (w : t.val ∈ D.scope S) (m : f ∈ D.forms S) :
    D.resetEnd t f ∈ D.forms S := by
  obtain ⟨a,z⟩ := D.in_forms.mp m
  refine D.in_forms.mpr ⟨?_,?_⟩
  · intro i v x b y c h p
    by_cases l : x=t.val
    · subst x
      have e : D.hue t.val=false := by simpa [resetEnd] using p
      have o := D.hue_false (D.gate t) e _ h
      rwa [o]
    rw [resetEnd,if_neg l] at p
    by_cases u : y=t.val
    · subst y
      cases e : D.hue t.val
      · simp [resetEnd,e]
      exact (l ((D.hue_true _).mp e x h)).elim
    rw [resetEnd,if_neg u]
    exact a i v x b y c h p
  intro b h
  rw [resetEnd,if_neg (show b≠t.val from fun e => h (e.symm ▸ w))]
  exact z _ h

noncomputable def statesAt (S : Finset D.Area) (t : D.Gate) (b : Bool) :=
  (D.forms S).filter fun f => D.activeAt t f=b

theorem margin_le (w : t.val ∈ D.scope S) :
    (D.statesAt S t true).card ≤ (D.statesAt S t false).card := by
  apply card_le_card_of_injOn (D.resetEnd t)
  · intro f m
    refine mem_filter.mpr ⟨D.reset_safe w (mem_filter.mp m).1,?_⟩
    simp [D.when_cold,lit,resetEnd]
  intro x a y b e
  funext v
  by_cases l : v=t.val
  · subst v
    exact D.same_active.mp ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)
  simpa [resetEnd,l] using congrFun e v

theorem margins (S : Finset D.Area) (t : D.Gate) :
    (D.statesAt S t false).card+(D.statesAt S t true).card=(D.forms S).card := by
  unfold statesAt
  rw [← card_filter_add_card_filter_not (s:=D.forms S) (p:=fun x => D.activeAt t x=false)]
  simp

theorem contact_sum (m : i ∈ S) (v : D.ties S i={t}) :
    (D.forms S).card=(D.statesAt (S.erase i) t false).card*(D.statesAt {i} t false).card+
      (D.statesAt (S.erase i) t true).card*(D.statesAt {i} t true).card := by
  obtain ⟨e,y⟩ := D.split_rows m v
  have eq : D.rowPairs S i t=
      (D.statesAt (S.erase i) t false ×ˢ D.statesAt {i} t false) ∪
      (D.statesAt (S.erase i) t true ×ˢ D.statesAt {i} t true) := by
    ext ⟨s,g⟩
    rw [D.at_rowPairs,← D.same_active]
    simp only [rows,statesAt,mem_union,mem_product,mem_filter]
    cases D.activeAt t s <;> cases D.activeAt t g <;> simp
  have dj : Disjoint (D.statesAt (S.erase i) t false ×ˢ D.statesAt {i} t false)
      (D.statesAt (S.erase i) t true ×ˢ D.statesAt {i} t true) := by
    apply disjoint_left.mpr
    rintro ⟨s,g⟩ a b
    have q := (mem_filter.mp (mem_product.mp a).1).2
    have p := (mem_filter.mp (mem_product.mp b).1).2
    exact Bool.false_ne_true (q.symm.trans p)
  rw [e,card_image_of_injOn y,eq,card_union_of_disjoint dj,card_product,card_product]

theorem contact_bound (m : i ∈ S) (v : D.ties S i={t}) :
    (D.forms (S.erase i)).card*(D.rows i).card ≤ 2*(D.forms S).card := by
  have u : t.val ∈ D.sites i ∩ D.scope (S.erase i) := by rw [D.leaf_scope v];simp
  obtain ⟨p,q⟩ := mem_inter.mp u
  have b : t.val ∈ D.scope {i} := by simpa [scope] using p
  have f := D.margin_le q
  have g := D.margin_le b
  rw [D.contact_sum m v,← D.margins _ t,rows,← D.margins {i} t]
  obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le f
  obtain ⟨s,w⟩ := Nat.exists_eq_add_of_le g
  rw [h,w]
  simp only [add_mul,mul_add,two_mul]
  omega

end Hex.Honey.World
