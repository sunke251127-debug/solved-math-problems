import MarkedTail

/-! The index of the exceptional region is even, and its Boolean
marker list suffices to recover every coefficient. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area}
variable {L M : List D.Area} {v w : D.Area}


theorem parity_prefix (a : D.TwoKinds) (z : r ∉ D.hubs) (h : (L++r::M).IsChain D.nextRegion)
    (b : (L++r::M).head?=some i) :
    D.isHub i=decide (L.length%2=1) := by
  induction L generalizing i with
  | nil =>
    simp at b
    rw [← b]
    exact decide_eq_false z
  | cons j L ih =>
    rw [List.cons_append] at h b
    rw [List.head?_cons,Option.some.injEq] at b
    subst j
    obtain ⟨v,t,e⟩ : ∃ v t,L++r::M=v::t := by
      cases L with
      | nil => exact ⟨_,_,rfl⟩
      | cons => exact ⟨_,_,rfl⟩
    have y := ih (List.isChain_cons.mp h).2 (i:=v) (by rw [e];rfl)
    rw [e] at h
    have f := D.alternate_flag a h.rel_head
    rw [y] at f
    rw [List.length_cons]
    rcases Nat.mod_two_eq_zero_or_one L.length with o|o
    · simpa [o,show (L.length+1)%2=1 by omega] using congrArg Bool.not f.symm
    simpa [o,show (L.length+1)%2=0 by omega] using congrArg Bool.not f.symm

structure Traversal (n : ℕ) (L : List D.Area) : Prop where
  simple : L.Nodup
  full : L.toFinset=univ
  size : L.length=2*n+1
  linear : L.IsChain D.nextRegion

theorem Traversal.other {D : World} {L : List D.Area} (b : D.Traversal n L) :
    D.Traversal n L.reverse :=
  ⟨by simpa using b.simple,by simpa using b.full,by simpa using b.size,D.reverse_chain b.linear⟩

def markerWord (l r : ℕ) := List.replicate l false ++ true :: List.replicate r false

theorem mark_at (d : (L++r::M).Nodup) :
    D.markers r (L++r::M)=markerWord L.length M.length := by
  obtain ⟨_,h,b⟩ := List.nodup_append.mp d
  have l : r ∉ L := fun e => b r e r List.mem_cons_self rfl
  have w (U : List D.Area) (p : r ∉ U) :
      D.markers r U=List.replicate U.length false := by
    induction U with
    | nil => rfl
    | cons i U ih =>
      have e : i ≠ r := fun g => p (List.mem_cons.mpr (.inl g.symm))
      have z := ih (fun x => p (List.mem_cons_of_mem _ x))
      simp [markers] at z
      simp [markers,List.replicate_succ,e,z]
  have x := w L l
  have y := w M (List.nodup_cons.mp h).1
  unfold markers at *
  simp only [markerWord,List.map_append,List.map_cons,x,y,decide_true]

set_option maxHeartbeats 1300000 in
theorem marked_value (p : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1)
    (q : D.ExtraPath n r) (b : D.Traversal n (L++r::M)) :
    L.length%2=0 ∧ frequency D.A=payAll (markerWord L.length M.length) := by
  obtain ⟨s,y,u,_⟩ := D.one_root p a g
  have c := q.2.2.1
  have no : r ∉ D.hubs := fun z => by have := (D.atHub.mp z).1;have := c.1;omega
  have z {i : D.Area} := D.parity_prefix (i:=i) (L:=L) (M:=M) q.1 no b.linear
  rw [← D.mark_at b.simple]
  generalize h : L++r::M=U at b z ⊢
  haveI : Nonempty D.Area := ⟨r⟩
  have f := b.size
  match U with
  | [] => simp at f
  | [i] => simp at f;omega
  | i::j::V =>
    obtain ⟨t,l⟩ := D.head_leaf q.1.binary u (by omega) b.linear b.simple b.full
    have yi : D.isHub i=false := decide_eq_false (D.head_is_large s c.1 l)
    have zj : D.isHub j=true := by rw [D.alternate_flag q.1 b.linear.rel_head,yi];rfl
    have o := z (i:=i) rfl
    rw [yi,eq_comm,decide_eq_false_iff_not] at o
    refine ⟨by omega,?_⟩
    have v := D.extra_rates p a g c
    obtain ⟨_,t',x,w⟩ := b.linear.rel_head
    rw [l,mem_singleton] at x
    subst t'
    have m : i ∈ (i::j::V).toFinset := by simp
    have e : t ∈ D.joint i := l.symm ▸ mem_singleton_self t
    have k := D.tip_removed q.1.binary b.simple (List.mem_cons_self : j ∈ j::V) e w
    have r₀ := v i t e t e
    rw [if_pos rfl,yi] at r₀
    have a₀ : D.ties (i::j::V).toFinset i={t} := by rw [b.full,D.ties_all,l]
    funext d
    let F : Rate := fun _ n => if n=d then 1 else 0
    have eq : frequency D.A d=D.payout univ t F := D.exact_frequency d
    rw [eq,← b.full,D.payout_step m a₀ e F (Or.inr (fun _ _ _ => rfl)) r₀,
      D.drop_region b.simple,D.marked_tail q.1 v (D.extra_hues c)
        (List.isChain_cons_cons.mp b.linear).2 (List.nodup_cons.mp b.simple).2 w k,zj]
    rfl

end Hex.Honey.World
