import SievePorts

/-! Counts obtained from the entire list, including joint activation
of pairs. All numbers refer to the actual rows in the ambient region. -/
namespace Hex.Honey.Charge
open Finset Frontier
open scoped Classical
variable {m n k : ℕ} {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}
variable {D : World} {i : D.Area} {c : Bool} {t u : D.Gate}

def fires (p : Fin m × Bool) (v : Tag) : Bool := v.a.testBit p.1.val == p.2

def one (L : List Tag) (p : Fin m × Bool) := (L.filter (fires p)).length
def two (L : List Tag) (p q : Fin m × Bool) :=
  (L.filter fun v => fires p v && fires q v).length
def quiet (L : List Tag) (P : List (Fin m × Bool)) :=
  (L.filter fun v => P.all fun p => !fires p v).length

theorem Menu.row_count (a : Menu R n L P) (K : D.Key i R.rel c)
    (S : Finset (D.Block → Bool)) (p : Tag → Bool)
    (inc : S ⊆ D.rows i)
    (q : ∀ v ∈ L, p v=true ↔ K.row (value m v.a) ∈ S) :
    S.card=(L.filter p).length := by
  let F := fun v : Tag => K.row (value m v.a)
  have e : S=(L.filter p).toFinset.image F := by
    ext s
    constructor
    · intro h
      obtain ⟨f,y,rfl⟩ := K.row_full (inc h)
      obtain ⟨v,u,rfl⟩ := a.rows.find y
      have l := List.mem_toFinset.mp u
      exact mem_image.mpr ⟨v,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨l,(q v l).mpr h⟩),rfl⟩
    intro h
    obtain ⟨v,b,rfl⟩ := mem_image.mp h
    obtain ⟨u,w⟩ := List.mem_filter.mp (List.mem_toFinset.mp b)
    exact (q _ u).mp w
  have r : (L.filter p).toFinset ⊆ L.toFinset :=
    fun _ h => List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp h)).1
  have z : Set.InjOn F (↑(L.filter p).toFinset) := fun _ b _ d h =>
    a.rows.separate (r b) (r d) (K.row_inj h)
  have uniq : L.Nodup := List.Nodup.of_map _ a.rows.diff
  rw [e,card_image_iff.mpr z,List.toFinset_card_of_nodup (uniq.filter p)]

theorem Menu.size (a : Menu R n L P) (K : D.Key i R.rel c) :
    (D.rows i).card=L.length := by
  have h := a.row_count K (D.rows i) (fun _ => true) (Subset.refl _)
    (fun _ b => iff_of_true rfl (K.row_ok (Tag.order (a.rows.ok _ b))))
  simpa using h

theorem Menu.lit (a : Menu R n L P) (K : D.Key i R.rel c) (y : t ∈ D.joint i) :
    (D.hot i t).card=one L (K.flag t) := by
  refine a.row_count K _ _ (filter_subset ..) ?_
  intro v l
  rw [World.hot,mem_filter,and_iff_right (K.row_ok (Tag.order (a.rows.ok _ l))),K.row_lit y]
  exact beq_iff_eq

theorem Menu.both (a : Menu R n L P) (K : D.Key i R.rel c)
    (y : t ∈ D.joint i) (z : u ∈ D.joint i) :
    (D.hot i t ∩ D.hot i u).card=two L (K.flag t) (K.flag u) := by
  refine a.row_count K _ _ (inter_subset_left.trans (filter_subset ..)) ?_
  intro v l
  simp only [World.hot,mem_inter,mem_filter,K.row_ok (Tag.order (a.rows.ok _ l)),true_and,
    K.row_lit y,K.row_lit z,Bool.and_eq_true,fires,beq_iff_eq,Lit,value]

theorem Menu.off (a : Menu R n L P) (K : D.Key i R.rel c)
    (w : ∀ t ∈ D.joint i, K.flag t ∈ P) : quiet L P ≤ (D.cold i).card := by
  let b := fun f => ∀ p ∈ P, ¬Lit f p
  let S := (D.rows i).filter fun s => ∃ f, OrderStates R.rel f ∧ K.row f=s ∧ b f
  have h : S.card=quiet L P := by
    refine a.row_count K _ _ (filter_subset ..) ?_
    intro v l
    have g := Tag.order (a.rows.ok _ l)
    simp only [S,mem_filter,K.row_ok g,true_and,K.row_inj.eq_iff,List.all_eq_true,
      Bool.not_eq_true',fires,beq_eq_false_iff_ne]
    constructor
    · intro r
      exact ⟨_,g,rfl,r⟩
    rintro ⟨f,_,rfl,d⟩
    exact d
  rw [← h]
  apply card_le_card
  intro s m
  obtain ⟨y,f,_,rfl,d⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨y,fun t u v => d _ (w _ u) ((K.row_lit u).mp v)⟩

end Hex.Honey.Charge
