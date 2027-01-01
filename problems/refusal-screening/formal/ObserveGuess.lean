import ObserveContain

namespace Screening.Observation
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι] {m : ℕ}

theorem in_population (x : ι → Bool) (h : mass univ x=m) : x ∈ population ι m := by
  refine mem_image.mpr ⟨out false x,mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
  · simpa [mass,out] using h
  funext i
  simp [code,out]

theorem equality_read (x y : ι → Bool) (hx : mass univ x=m) (hy : mass univ y=m) :
    asks (univ \ out false y) false x ↔ x=y := by
  constructor
  · intro a
    apply out_injective false
    have d : out false x ⊆ out false y := by
      intro i hi
      by_contra n
      exact (mem_filter.mp hi).2 (a i (mem_sdiff.mpr ⟨mem_univ i,n⟩))
    exact eq_of_subset_of_card_le d (by simpa [out,mass] using hy.le.trans hx.ge)
  rintro rfl i hi
  have v := (mem_sdiff.mp hi).2
  simpa [out] using v

def guess : List (ι → Bool) → Query ι
  | [] => .leaf
  | y::l => .node (univ \ out false y) false .leaf (guess l)

theorem guess_length (l : List (ι → Bool)) : depth (guess l) = l.length := by
  induction l <;> simp_all [depth, guess]

theorem guess_size (l : List (ι → Bool)) (h : ∀ x ∈ l, mass univ x=m) :
    sized m (guess l) := by
  induction l with
  | nil => trivial
  | cons y l ih =>
    have d := h y (by simp)
    refine ⟨?_,trivial,ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩
    have a : univ \ (univ \ out false y) = out false y := by ext; simp
    rw [a]
    simpa [out,mass] using d.le

theorem guess_unique (l : List (ι → Bool)) (z x y : ι → Bool)
    (hx : mass univ x=m) (hy : mass univ y=m) (good : ∀ u ∈ l, mass univ u=m)
    (a : x=z ∨ x ∈ l) (b : y=z ∨ y ∈ l) (s : same (guess l) x y) : x=y := by
  induction l with
  | nil => simp only [List.not_mem_nil,or_false] at a b; exact a.trans b.symm
  | cons i l ih =>
    have w := good i (by simp)
    rw [guess,same,equality_read x i hx w,equality_read y i hy w] at s
    rcases s with ⟨p,q,_⟩|⟨p,q,r⟩
    · exact p.trans q.symm
    simp only [List.mem_cons,p,q,false_or] at a b
    exact ih (fun u hu => good u (List.mem_cons_of_mem _ hu)) a b r

theorem critical_tight (size : Fintype.card ι = 2*m) :
    ∃ q : Query ι, sized m q ∧ depth q=(2*m).choose m - 1 ∧
       (∀ x y : ι → Bool, mass univ x=m → mass univ y=m → same q x y → x=y) ∧
       ∀ q' : Query ι, sized m q' → (∀ x y : ι → Bool, mass univ x=m → mass univ y=m →
         same q' x y → x=y) → depth q ≤ depth q' := by
  classical
  obtain ⟨z,a⟩ := mass_witness (F:=(univ : Finset ι)) (k:=m) (by rw [card_univ,size]; omega)
  let L := ((population ι m).erase z).toList
  have h : ∀ x ∈ L, mass univ x=m := fun x hx =>
    pop_mass x (mem_erase.mp (mem_toList.mp hx)).2
  have b : ∀ x, mass univ x=m → x=z ∨ x ∈ L := by
    intro x hx
    by_cases t : x=z
    · exact .inl t
    exact .inr (mem_toList.mpr (mem_erase.mpr ⟨t,in_population x hx⟩))
  have d : depth (guess L)=(2*m).choose m - 1 := by
    rw [guess_length,length_toList,card_erase_of_mem (in_population z a),pop_card,size]
  refine ⟨_,guess_size _ h,d,fun x y hx hy =>
    guess_unique L z x y hx hy h (b x hx) (b y hy),?_⟩
  intro q g k
  have w := containment_lower (u:=0) size q g k
  change (2*m).choose m ≤ depth q * (m.choose m) + 1 at w
  rw [Nat.choose_self,Nat.mul_one] at w
  omega

end Screening.Observation
