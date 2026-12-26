import RunCount

namespace Hex.Honey
open Finset
def Slim (A : Finset Pt) (p : Pt) :=
  ∀ q ∈ A, ∀ r ∈ A, Adj p q → Adj p r → q=r ∨ Adj q r
def shortMask (m : Mask) : Prop :=
  ∀ i j, m i=true → m j=true → i=j ∨ i+1=j ∨ j+1=i
instance (m : Mask) : Decidable (shortMask m) := by unfold shortMask;infer_instance

set_option maxHeartbeats 7000000 in
theorem checked_short (m : Mask) (a : shortMask m) :
    six m ≤ 2 ∧ (0 < six m → six (turn m)+1=six m) := by
  revert a
  refine cases6 (P:=fun r => shortMask r → six r ≤ 2 ∧
    (0 < six r → six (turn r)+1=six r)) ?_ m
  decide +kernel

variable {A L : Finset Pt} {p q r : Pt} {i j : I}

theorem adjacent_dir (p : Pt) (i j : I) :
    Adj (p+dir i) (p+dir j) ↔ i+1=j ∨ j+1=i := by
  constructor
  · rintro ⟨k,m⟩
    rw [add_assoc] at m
    exact (show ∀ i j k : I, dir i+dir k=dir j → i+1=j ∨ j+1=i by decide +kernel)
        i j k (add_left_cancel m)
  · rintro (rfl|rfl)
    · exact next_adj ..
    · exact (next_adj ..).symm

theorem slim_mask : Slim A p ↔ shortMask (ringBits A p) := by
  constructor
  · intro h i j a b
    have z := h _ ((true_bits ..).mp a) _ ((true_bits ..).mp b) ⟨i,rfl⟩ ⟨j,rfl⟩
    exact z.imp (fun e => dir_inj (add_left_cancel e)) (adjacent_dir ..).mp
  · rintro h q a r b ⟨i,rfl⟩ ⟨j,rfl⟩
    exact (h i j ((true_bits ..).mpr a) ((true_bits ..).mpr b)).imp
      (fun e => congrArg (fun t => p+dir t) e) (adjacent_dir ..).mpr

theorem Slim.mono (h : Slim A p) (s : L ⊆ A) : Slim L p :=
  fun _ m _ n => h _ (s m) _ (s n)

theorem Slim.bound (h : Slim A p) : degreeA A p ≤ 2 := by
  rw [degree_six]
  exact (checked_short _ (slim_mask.mp h)).1

theorem Slim.join_eq (h : Slim A p) (n : p ∉ A) (a : 0 < degreeA A p) :
    joinN {p} A=1 := by
  have d := disjoint_singleton_left.mpr n
  have t := join_sum d
  have z := tips_formula d
  rw [z,segs_one n,twice_one n,twice_one_right,degree_six] at t
  rw [degree_six] at a
  have := (checked_short _ (slim_mask.mp h)).2 a
  omega

theorem Meets.short_path (m : Meets A) {p : Pt} (a : p ∈ A) (s : p ∈ L)
    (h : ∀ x ∈ A, x ∉ L → Slim A x) (q) (b : q ∈ A) :
    q ∈ L ∨ ∃ r ∈ L, r ∈ A ∧ Adj r q := by
  refine m (fun y => y ∈ L ∨ ∃ z ∈ L, z ∈ A ∧ Adj z y) ?_ _ a (.inl s) q b
  intro x u y v g t
  rcases t with w|⟨z,k,i,f⟩
  · exact .inr ⟨x,w,u,g⟩
  · by_cases l : x ∈ L
    · exact .inr ⟨x,l,u,g⟩
    exact (h x u l _ i _ v f.symm g).elim (fun e => .inl (e ▸ k))
      (fun e => .inr ⟨z,k,i,e⟩)

theorem clique_size (m : Meets A) (s : ∀ p ∈ A, Slim A p) : A.card ≤ 3 := by
  rcases A.eq_empty_or_nonempty with rfl|⟨p,h⟩
  · simp
  have all (q) (a : q ∈ A) (n : q ≠ p) : Adj p q := by
    obtain ⟨r,u,_,g⟩ := (m.short_path h (mem_singleton_self p)
      (fun v b _ => s _ b) q a).resolve_left (by simpa only [mem_singleton] using n)
    rwa [mem_singleton.mp u] at g
  have u : A.erase p ⊆ (links A p).image (fun i => p+dir i) := by
    intro q b
    obtain ⟨n,a⟩ := mem_erase.mp b
    obtain ⟨i,rfl⟩ := all q a n
    exact mem_image.mpr ⟨i,in_links.mpr a,rfl⟩
  have g := ((card_le_card u).trans card_image_le).trans (s p h).bound
  rw [card_erase_of_mem h] at g
  omega
end Hex.Honey
