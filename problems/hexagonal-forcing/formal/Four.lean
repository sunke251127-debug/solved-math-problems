import ExpandRegion

namespace Hex.Honey
open Finset
def fourAt (m : Mask) (g : I) :=
  m g=false ∧ m (g+1)=true ∧ m (g+2)=true ∧
  m (g+3)=false ∧ m (g+4)=true ∧ m (g+5)=true
instance (m g) : Decidable (fourAt m g) := by unfold fourAt; infer_instance
def noThree (m : Mask) := ∀ i, m i=true → m (i-1)=true → m (i+1)=true → False
instance (m) : Decidable (noThree m) := by unfold noThree;infer_instance

set_option maxHeartbeats 7000000 in
theorem gaps (m : Mask) (h : six m=4) (n : noThree m) (c : Bool) :
    ∃ g, fourAt m g ∧ (!tint g)=c := by
  revert h n c
  refine cases6 (P:=fun r => six r=4 → noThree r → ∀ c, ∃ g, fourAt r g ∧ (!tint g)=c) ?_ m
  decide +kernel

theorem index_six (g i : I) :
    i=g ∨ i=g+1 ∨ i=g+2 ∨ i=g+3 ∨ i=g+4 ∨ i=g+5 := by
  exact (show ∀ g i : I, i=g ∨ i=g+1 ∨ i=g+2 ∨ i=g+3 ∨ i=g+4 ∨ i=g+5 by
    decide +kernel) _ _

theorem four_shift {m : Mask} {g : I} (f : fourAt m g) : fourAt m (g+3) := by
  obtain ⟨a,b,c,d,e,t⟩ := f
  unfold fourAt
  rw [(show ∀ i : I, i+3+1=i+4 by decide +kernel),
    (show ∀ i : I, i+3+2=i+5 by decide +kernel),
    (show ∀ i : I, i+3+3=i by decide +kernel),
    (show ∀ i : I, i+3+4=i+1 by decide +kernel),
    (show ∀ i : I, i+3+5=i+2 by decide +kernel)]
  exact ⟨d,e,t,a,b,c⟩

variable {A : Finset Pt} {p : Pt}
theorem star_card (m : p ∈ A) (e : ∀ q ∈ A, q ≠ p → Adj p q) :
    degreeA A p=A.card-1 := by
  have eq : (links A p).image (fun i => p+dir i)=A.erase p := by
    ext q
    rw [mem_image,mem_erase]
    constructor
    · rintro ⟨i,a,rfl⟩
      exact ⟨(Adj.ne ⟨i,rfl⟩).symm,in_links.mp a⟩
    · rintro ⟨a,b⟩
      obtain ⟨i,rfl⟩ := e q b a
      exact ⟨i,in_links.mpr b,rfl⟩
  rw [← card_erase_of_mem m,← eq,card_image_of_injective _ (fun i j t =>
    dir_inj (add_left_cancel t))]
  rfl

theorem no_three (s : ∀ q ∈ A, q ≠ p → Slim A q) : noThree (ringBits A p) := by
  intro i a b c
  have v := s _ ((true_bits ..).mp a) (Adj.ne ⟨i,rfl⟩).symm
  have g := v _ ((true_bits ..).mp b) _ ((true_bits ..).mp c)
    ((adjacent_dir ..).mpr (.inr ((show ∀ i : I, i-1+1=i by decide +kernel) _))) (next_adj p i)
  rw [adjacent_dir] at g
  have h := g.imp_left (fun u => dir_inj (add_left_cancel u))
  exact (show ∀ i : I, ¬(i-1=i+1 ∨ i-1+1=i+1 ∨ i+1+1=i-1) by decide +kernel) i h

namespace Sector
variable {Y : Type} [Fintype Y] {Q : Sector Y} {i : Y} {g : I} {q : Pt}

structure Frame (Q : Sector Y) (p : Pt) (g : I) : Prop where
  four : Q.qnum=4
  single : Q.y=0
  short : ∀ i, Q.len i ≤ 1
  center : Q.core={p}
  pattern : fourAt (ringBits Q.A p) g

theorem frame (h : Q.qnum=4) (d : Q.data.D=0) (c : Bool) :
    ∃ p g, Q.Frame p g ∧ (!tint g)=c := by
  obtain ⟨x,a,z⟩ := Q.data.shape_four h d
  change Q.x=4 at x
  change Q.y=0 at a
  change Q.z=1 at z
  have w := Q.extent_ge a
  have e := Q.extent_eq a
  have t := Q.core_size a
  have k : Q.lines=0 := by omega
  have short (i) : Q.len i ≤ 1 := by
    by_contra! n
    have u := Q.is_long.mpr n
    rw [card_eq_zero.mp k] at u
    exact notMem_empty _ u
  obtain ⟨p,r⟩ := card_eq_one.mp (show Q.core.card=1 by omega)
  have here : p ∈ Q.core := by rw [r]; simp
  have m := Q.csub here
  have n (q) (mq : q ∈ Q.A) (v : q ≠ p) : Adj p q := by
    have off : q ∉ Q.core := by simpa [r]
    obtain ⟨u,i,l⟩ := degree_pos.mp (close_to_core Q.flat.linked Q.csub ⟨_,here⟩ Q.slim mq off)
    rw [r,mem_singleton] at i
    exact i ▸ l.symm
  have card := Q.area
  have count := star_card m n
  rw [degree_six] at count
  have th := no_three (p:=p) (A:=Q.A)
    (fun q m v => Q.slim q m (by simpa [r]))
  obtain ⟨g,b,k'⟩ := gaps _ (by omega : six (ringBits Q.A p)=4) th c
  exact ⟨p,g,⟨h,a,short,r,b⟩,k'⟩

theorem Frame.other (f : Q.Frame p g) : Q.Frame p (g+3) :=
  ⟨f.four,f.single,f.short,f.center,four_shift f.pattern⟩

theorem Frame.here (f : Q.Frame p g) : p ∈ Q.A := Q.csub (by rw [f.center];simp)

theorem Frame.none (f : Q.Frame p g) (i) : i ∉ Q.tags p := by
  intro a
  have v := (Q.kept.mp (show p ∈ Q.core by rw [f.center];simp)).2 i a
  have := f.short i
  omega

theorem Frame.places (f : Q.Frame p g) (m : q ∈ Q.A) :
    q=p ∨ q=p+dir (g+1) ∨ q=p+dir (g+2) ∨ q=p+dir (g+4) ∨ q=p+dir (g+5) := by
  by_cases e : q=p
  · exact .inl e
  have n : q ∉ Q.core := by simpa [f.center]
  obtain ⟨u,w,j⟩ := degree_pos.mp (close_to_core Q.flat.linked Q.csub
    (show Q.core.Nonempty by rw [f.center]; simp) Q.slim m n)
  rw [f.center,mem_singleton] at w
  obtain ⟨i,rfl⟩ := (show Adj p q by rw [← w];exact j.symm)
  have k := (true_bits ..).mpr m
  obtain ⟨a,_,_,b,_,_⟩ := f.pattern
  rcases index_six g i with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all

end Sector
end Hex.Honey
