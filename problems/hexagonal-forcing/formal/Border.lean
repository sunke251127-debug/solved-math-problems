import Grid
namespace Hex.Honey
open Finset
open scoped symmDiff
variable {A D : Finset Pt} {p q : Pt} {e : Seg} {v : V} {i j : I}

theorem same_side (i : I) : side p i = side q i → p=q := by
  intro h
  exact add_right_cancel (show p+(delta i).1=q+(delta i).1 from congrArg Prod.fst h)

theorem side_unique (h : side q j=side p i) :
    q=p ∧ j=i ∨ q=p+dir i ∧ j=i+3 := by
  have t : ∀ i j : I, (delta j).2-(delta j).1=(delta i).2-(delta i).1 →
      j=i ∨ j=i+3 := by decide +kernel
  have d := congrArg (fun a : Seg => a.2-a.1) h
  simp only [side,shifted,add_sub_add_left_eq_sub] at d
  rcases t i j d with rfl|rfl
  · exact .inl ⟨same_side _ h,rfl⟩
  · exact .inr ⟨same_side _ (h.trans (side_opposite p i).symm),rfl⟩

theorem side_cell (p q : Pt) (i : I) : side p i ∈ sides q ↔ q=p ∨ q=p+dir i := by
  rw [mem_sides]
  constructor
  · rintro ⟨j,h⟩
    exact (side_unique h).imp And.left And.left
  · rintro (rfl|rfl)
    · exact ⟨i,rfl⟩
    · exact ⟨_,side_opposite p i⟩

theorem mem_side_edges (A : Finset Pt) (p : Pt) (i : I) :
    side p i ∈ edges A ↔ p ∈ A ∨ p+dir i ∈ A := by
  rw [mem_edges]
  simp_rw [side_cell]
  grind

def rim (A : Finset Pt) := (A ×ˢ (univ : Finset I)).biUnion (fun t =>
    if t.1 + dir t.2 ∈ A then ∅ else {side t.1 t.2})

theorem mem_rim : e ∈ rim A ↔ ∃ a ∈ A, ∃ i : I, a+dir i ∉ A ∧ side a i=e := by
  constructor
  · intro h
    obtain ⟨⟨a,i⟩,m,u⟩ := mem_biUnion.mp h
    change e ∈ (if a+dir i ∈ A then _ else _) at u
    split at u
    · exact (notMem_empty e u).elim
    · exact ⟨a,(mem_product.mp m).1,i,by assumption,(mem_singleton.mp u).symm⟩
  · rintro ⟨a,m,i,n,rfl⟩
    exact mem_biUnion.mpr ⟨(a,i),mem_product.mpr ⟨m,mem_univ _⟩,by
      change side a i ∈ (if a+dir i ∈ A then (∅ : Finset Seg) else {side a i})
      rw [if_neg n]
      exact mem_singleton_self _⟩

theorem rim_sub (A : Finset Pt) : rim A ⊆ edges A := by
  intro e he
  obtain ⟨a,m,i,_,rfl⟩ := mem_rim.mp he
  exact has_edge m i

theorem opposite_dir (p : Pt) (i : I) : p + dir i + dir (i+3) = p := by
  rw [add_assoc,(show ∀ j : I, dir j + dir (j+3)=0 by decide +kernel),add_zero]

theorem side_rim (A : Finset Pt) (p : Pt) (i : I) :
    side p i ∈ rim A ↔ (p ∈ A ∧ p+dir i ∉ A) ∨ (p+dir i ∈ A ∧ p ∉ A) := by
  rw [mem_rim]
  constructor
  · rintro ⟨a,m,j,n,g⟩
    rcases side_unique g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨m,n⟩
    · rw [opposite_dir] at n
      exact .inr ⟨m,n⟩
  · rintro (⟨m,n⟩|⟨m,n⟩)
    · exact ⟨p,m,i,n,rfl⟩
    · exact ⟨_,m,i+3,by rwa [opposite_dir],side_opposite p i⟩

theorem rim_diff (A D : Finset Pt) : rim (A ∆ D) = rim A ∆ rim D := by
  ext e
  by_cases t : ∃ p i, side p i=e
  · obtain ⟨p,i,rfl⟩ := t
    simp only [side_rim,mem_symmDiff]
    tauto
  · have nope (L : Finset Pt) : e ∉ rim L := by
      intro h
      obtain ⟨p,_,i,_,q⟩ := mem_rim.mp h
      exact t ⟨p,i,q⟩
    simp [mem_symmDiff,nope]

@[simp] theorem rim_empty : rim ∅ = ∅ := by simp [rim]
@[simp] theorem rim_one (p : Pt) : rim {p}=sides p := by
  ext e
  rw [mem_rim,mem_sides]
  have h (i : I) : p+dir i ≠ p := (Adj.ne ⟨i,rfl⟩).symm
  simp [h]

theorem rim_nonempty (h : A.Nonempty) : (rim A).Nonempty := by
  obtain ⟨p,m,u⟩ := exists_max_image A Prod.fst h
  refine ⟨_,(side_rim A p 0).mpr (.inl ⟨m,fun g => ?_⟩)⟩
  have t := u _ g
  change p.1 + 1 ≤ p.1 at t
  omega

theorem rim_injective : Function.Injective rim := by
  intro A D h
  by_contra ne
  have hh := rim_nonempty (Finset.symmDiff_nonempty.mpr ne)
  rw [rim_diff,h,show rim D ∆ rim D = ∅ from Finset.symmDiff_eq_empty.mpr rfl] at hh
  exact not_nonempty_empty hh

theorem corner_filter (p : Pt) (i : I) :
    (sides p).filter (net.hit (corner p i)) = {side p i,side p (i+1)} := by
  ext e
  rw [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨m,n⟩
    obtain ⟨j,rfl⟩ := mem_sides.mp m
    rw [side_hit] at n
    rcases n with g|g
    · exact .inl (congrArg (side p) (corner_inj p g))
    · have q : ∀ i j : I, j-1=i → j=i+1 := by decide +kernel
      exact .inr (congrArg (side p) (q i j (corner_inj p g)))
  · rintro (rfl|rfl)
    · exact ⟨has_side ..,(side_hit ..).mpr (.inl rfl)⟩
    · have q : ∀ i : I, i+1-1=i := by decide +kernel
      exact ⟨has_side ..,(side_hit ..).mpr (.inr (congrArg (corner p) (q i)))⟩

theorem degree_sides (p : Pt) (v : V) :
    net.degree (sides p) v = if v ∈ corners p then 2 else 0 := by
  split
  next h =>
    obtain ⟨i,rfl⟩ := mem_corners.mp h
    have ne : side p i ≠ side p (i+1) := fun t =>
      (show ∀ j : I, j ≠ j+1 by decide +kernel) i (side_inj p t)
    simp [Net.degree,corner_filter,ne]
  next n =>
    have g : (sides p).filter (net.hit v) = ∅ := by
      ext e
      simp only [mem_filter,notMem_empty,iff_false]
      rintro ⟨m,t⟩
      exact t.elim (fun a => n (a ▸ (sides_ends m).1)) fun a => n (a ▸ (sides_ends m).2)
    rw [Net.degree,g,card_empty]

theorem trace_rim (A : Finset Pt) (S : Finset V) : net.trace S (rim A)=∅ := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A na ih =>
    rw [show insert a A={a} ∆ A by rw [symmDiff_eq_union (disjoint_singleton_left.mpr na),singleton_union],
        rim_diff,net.trace_diff,ih,rim_one]
    ext v
    simp [mem_symmDiff,Net.trace,degree_sides]
    split <;> intro <;> rfl

theorem even_rim (A : Finset Pt) (v : V) : net.degree (rim A) v % 2=0 := by
  by_contra n
  have t : v ∈ net.trace {v} (rim A) :=
    mem_filter.mpr ⟨mem_singleton_self _,by omega⟩
  rw [trace_rim] at t
  exact notMem_empty v t
end Hex.Honey
