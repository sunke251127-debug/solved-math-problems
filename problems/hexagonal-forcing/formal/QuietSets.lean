import SparseRows

/-! Count rows left after an arbitrary subset of the shared terminals
has been forced to the inactive state. The test uses only the size
of the subset and counts on a checked presentation of the clip. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i : D.Area} {K W : Finset D.Gate}

noncomputable def reserve (i : D.Area) (K : Finset D.Gate) :=
  (D.rows i).filter fun s => ∀ t ∈ K, ¬D.lit t s

def ReserveLaw (i : D.Area) (f : ℕ → ℕ) :=
  ∀ K ⊆ D.joint i, f K.card ≤ (D.reserve i K).card

def floorSix (n : ℕ) :=
  [21,21,19,17,15,14][n]?.getD 13

theorem reserve_anti (i : D.Area) (w : W ⊆ K) :
    D.reserve i K ⊆ D.reserve i W :=
  fun _ b => mem_filter.mpr ⟨(mem_filter.mp b).1,fun _ m => (mem_filter.mp b).2 _ (w m)⟩

end Hex.Honey.World

namespace Hex.Honey.Charge
open Finset Frontier World
open scoped Classical
variable {m n : ℕ} {B : List Pt} {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}
variable {D : World} {i : D.Area} {c : Bool} {W : Finset D.Gate}

theorem Menu.reserve_count (a : Menu R n L P) (K : D.Key i R.rel c)
    (s : W ⊆ D.joint i) (Q : List (Fin m × Bool))
    (e : Q.toFinset=W.image K.flag) : (D.reserve i W).card=quiet L Q := by
  refine a.row_count K _ _ (filter_subset ..) ?_
  intro v l
  simp only [reserve,mem_filter,K.row_ok (Tag.order (a.rows.ok _ l)),true_and,
    List.all_eq_true,Bool.not_eq_true',fires,beq_eq_false_iff_ne]
  constructor
  · intro r t m h
    exact r _ (List.mem_toFinset.mp (e.symm ▸ mem_image_of_mem K.flag m)) ((K.row_lit (s m)).mp h)
  intro r p b
  obtain ⟨t,h,rfl⟩ := mem_image.mp (e ▸ List.mem_toFinset.mpr b)
  exact fun y => r t h ((K.row_lit (s h)).mpr y)

def reserveTest (L : List Tag) (P : List (Fin m × Bool)) (f : ℕ → ℕ) :=
  P.Nodup ∧ (P.sublists.all fun Q => decide (f Q.length ≤ quiet L Q))=true

theorem Menu.reserve_law (a : Menu R n L P) (K : D.Key i R.rel c)
    (w : ∀ t ∈ D.joint i, K.flag t ∈ P) {f : ℕ → ℕ} (h : reserveTest L P f) :
    D.ReserveLaw i f := by
  intro W s
  let Q := P.filter fun p => decide (p ∈ W.image K.flag)
  have sub : Q.Sublist P := List.filter_sublist
  have e : Q.toFinset=W.image K.flag := by
    ext p
    simp only [Q,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    apply and_iff_right_of_imp
    rintro x
    obtain ⟨t,b,rfl⟩ := mem_image.mp x
    exact w _ (s b)
  have j : Set.InjOn K.flag (↑W) :=
    fun _ b _ d z => K.flag_inj (s b) (s d) (congrArg Prod.fst z)
  rw [a.reserve_count K s Q e,← card_image_iff.mpr j,← e,List.toFinset_card_of_nodup
    (sub.nodup h.1)]
  exact of_decide_eq_true (List.all_eq_true.mp h.2 _ (List.mem_sublists.mpr sub))

theorem Verified.reserve_full (a : Verified B R 0 L P)
    {f : ℕ → ℕ} (z : reserveTest L P f)
    (h : (D.sector i).Compact) (d : D.Separated) (b : Congruent B.toFinset (D.clip i)) :
    D.ReserveLaw i f := by
  obtain ⟨_,F,y⟩ := b
  obtain ⟨C⟩ := a.key
  obtain ⟨K⟩ := D.region_key h C F y.symm
  exact a.reserve_law K (a.full_flag K d) z

end Hex.Honey.Charge
