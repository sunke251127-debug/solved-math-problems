import Crescent

/-! A deficit in the number of cells of a parallel set is permanent.
At maximum size, an excess edge is permanent too. This permits pruning
before the full neutral core has been generated. -/
namespace Hex.Honey
open Finset
variable {K A : Finset Pt} {x p u v : Pt}

def Spoiled (K : Finset Pt) := (swell K).card < 3*K.card+4 ∨
  (swell K).card=3*K.card+4 ∧ 7*K.card+5 < spanE (swell K)
def Sharp (K : Finset Pt) := (swell K).card=3*K.card+4 ∧ spanE (swell K)=7*K.card+5

theorem new_degree (b : u ∈ front x p) :
    3 ≤ degreeA (swell (insert p K)) u := by
  have w := wheel_swell (mem_insert_self p K)
  have h := wheel_degree (mem_nbr.mp (mem_sdiff.mp b).1)
  rw [degree_nbr] at h ⊢
  exact h.trans (card_le_card (inter_subset_inter (Subset.refl _) w))

theorem grow_span (m : x ∈ K) (a : Adj x p) (d : Disjoint (front x p) (swell K)) :
    spanE (swell K)+7 ≤ spanE (swell (insert p K)) ∧
    (spanE (swell (insert p K)) ≤ spanE (swell K)+7 →
      ∀ u ∈ front x p, ∀ v ∈ swell K, Adj u v → v=p ∨ v ∈ wheel x) := by
  have b := span_sum d
  rw [← swell_step m a] at b
  have f := front_span a
  have s : (∑ _ ∈ front x p, (3:ℕ))=9 := by simp [front_size a]
  have h := sum_le_sum (s:=front x p) (fun _ e => new_degree (K:=K) e)
  refine ⟨by omega,fun r u y v g t => ?_⟩
  by_contra n
  have o : v ∉ wheel p := by
    intro l
    rcases in_wheel.mp l with eq|l
    · exact n (.inl eq)
    · exact disjoint_left.mp d (mem_sdiff.mpr ⟨mem_nbr.mpr l,fun e => n (.inr e)⟩) g
  have z : 3 < degreeA (swell (insert p K)) u := by
    have w := wheel_swell (mem_insert_self p K)
    have j := wheel_degree (mem_nbr.mp (mem_sdiff.mp y).1)
    rw [degree_nbr] at j ⊢
    refine lt_of_le_of_lt j (card_lt_card ⟨inter_subset_inter (Subset.refl _) w,?_⟩)
    have e : v ∈ swell (insert p K) := by
      rw [swell_step m a]
      exact mem_union_right _ g
    exact fun q => o (mem_inter.mp (q (mem_inter.mpr ⟨mem_nbr.mpr t,e⟩))).2
  have := sum_lt_sum (fun _ e => new_degree (K:=K) e) ⟨u,y,z⟩
  omega

theorem grow_cells (m : x ∈ K) (a : Adj x p) :
    (swell (insert p K)).card+(front x p ∩ swell K).card=(swell K).card+3 := by
  rw [swell_step m a,card_union_add_card_inter,front_size a,add_comm]

theorem spoiled_add (m : x ∈ K) (a : Adj x p) (n : p ∉ K) (h : Spoiled K) :
    Spoiled (insert p K) := by
  have := grow_cells m a
  have := card_insert_of_notMem n
  have g : (front x p ∩ swell K).card=0 → spanE (swell K)+7 ≤ spanE (swell (insert p K)) :=
    fun y => (grow_span m a (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp y))).1
  unfold Spoiled at *
  omega

theorem extend_core (c : Meets A) (n : K.Nonempty) (s : K ⊆ A) (e : K ≠ A) :
    ∃ x ∈ K, ∃ p ∈ A, p ∉ K ∧ Adj x p := by
  by_contra! h
  obtain ⟨x,m⟩ := n
  refine e (Subset.antisymm s ?_)
  exact c (· ∈ K) (fun x _ p b a k => by_contra fun v => h x k p b v a) x (s m) m

set_option maxHeartbeats 500000 in
theorem no_spoil (c : Meets A) (q : Sharp A) {K : Finset Pt} (s : K ⊆ A) (n : K.Nonempty) : ¬Spoiled K := by
  by_cases e : K=A
  · subst K
    unfold Spoiled Sharp at *
    omega
  obtain ⟨x,m,p,b,v,a⟩ := extend_core c n s e
  exact fun h => no_spoil c q (insert_subset b s) (insert_nonempty ..) (spoiled_add m a v h)
termination_by A.card-K.card
decreasing_by
  have := card_lt_card (show K ⊂ A from ⟨s,fun y => e (Subset.antisymm s y)⟩)
  rw [card_insert_of_notMem v]
  omega

theorem sharp_step (c : Meets A) (q : Sharp A) (s : K ⊆ A) (h : Sharp K)
    (m : x ∈ K) (a : Adj x p) (b : p ∈ A) (n : p ∉ K) :
    Sharp (insert p K) ∧ Disjoint (front x p) (swell K) ∧
    ∀ u ∈ front x p, ∀ v ∈ swell K, Adj u v → v=p ∨ v ∈ wheel x := by
  have v := no_spoil c q (insert_subset b s) (insert_nonempty ..)
  have := grow_cells m a
  have := card_insert_of_notMem n
  unfold Spoiled at v
  unfold Sharp at *
  have d : Disjoint (front x p) (swell K) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  obtain ⟨e,g⟩ := grow_span m a d
  exact ⟨by omega,d,g (by omega)⟩

theorem sharp_start (c : Meets A) (q : Sharp A) (m : p ∈ A) : Sharp {p} := by
  have t : swell {p}=wheel p := by
    ext u
    rw [in_swell,in_wheel]
    simp
  have n : p ∉ nbr p := fun g => (mem_nbr.mp g).ne rfl
  have b : degreeA (wheel p) p=6 := by
    rw [degree_nbr,wheel,inter_eq_left.mpr (subset_insert ..),nbr_size]
  have u := sum_le_sum (s:=nbr p) (fun q h => wheel_degree (mem_nbr.mp h))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,nbr_size] at u
  have g := degree_internal (wheel p)
  rw [show (∑ v ∈ wheel p, degreeA (wheel p) v)=
    degreeA (wheel p) p+∑ v ∈ nbr p, degreeA (wheel p) v from sum_insert n] at g
  have f := no_spoil c q (singleton_subset_iff.mpr m) (singleton_nonempty _)
  unfold Spoiled at f
  unfold Sharp
  rw [t,wheel_size,card_singleton] at f ⊢
  omega

theorem Sector.core_sharp {Y : Type} [Fintype Y] (Q : Sector Y)
    (h : Q.Compact) (d : Q.data.D=0) : Sharp Q.core := by
  obtain ⟨_,_,k⟩ := Q.neutral h d
  have a := Q.saturated h d
  have w := card_union_of_disjoint (coat_left Q.core ∅)
  change (swell Q.core).card=Q.core.card+(halo Q.core).card at w
  rw [a.length] at w
  have := a.disk.shell.1
  have := a.size
  have := per_all (swell Q.core)
  unfold Sharp
  omega

end Hex.Honey
