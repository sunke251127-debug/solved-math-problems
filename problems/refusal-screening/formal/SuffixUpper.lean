import SuffixLower
/-! A constructive converse in the query game. Each choice of a residual
budget gives a single admissible initial list, with a continuation in every cell. -/
namespace Screening.Suffix
open Screening.Universal
open scoped Classical
variable {k n p b q : ℕ} {Q : Batch} {A B : Fam} {e : Adr → Adr}

def Covers (A B : Fam) (e : Adr → Adr) :=
  ∀ N R, A N R → ∃ S, B (e ⁻¹' N) S ∧ R ⊆ e '' S

theorem carry (cv : Covers A B e) (win : Play p b B) : Play p b A := by
  induction p generalizing b A B with
  | zero =>
    intro N R h x hx
    obtain ⟨S,hS,t⟩ := cv _ _ h
    obtain ⟨y,i,_⟩ := t hx
    exact win _ _ hS y i
  | succ p ih =>
    obtain ⟨D,c,h,go⟩ := win
    refine ⟨D.image e,c,le_trans (Nat.add_le_add_right Finset.card_image_le _) h,?_⟩
    intro ans
    apply ih _ (go (e ⁻¹' ans))
    rintro N R ⟨ag,R0,orig,rfl⟩
    obtain ⟨S,w,t⟩ := cv _ _ orig
    refine ⟨S \ (D : Lab),⟨?_,_,w,rfl⟩,?_⟩
    · intro x hx
      exact ag _ (Finset.mem_image_of_mem e hx)
    · rintro x ⟨hx,hn⟩
      obtain ⟨y,hy,rfl⟩ := t hx
      exact ⟨y,⟨hy,fun d => hn (Finset.mem_image_of_mem e d)⟩,rfl⟩

def batch (Y Z : Batch) : Batch :=
  insert [] (Y.image (pre true) ∪ Z.image (pre false))

theorem size (Y Z : Batch) : (batch Y Z).card ≤ 1+Y.card+Z.card := by
  have a := Finset.card_image_le (f:=pre true) (s:=Y)
  have c := Finset.card_image_le (f:=pre false) (s:=Z)
  have d := Finset.card_union_le (Y.image (pre true)) (Z.image (pre false))
  have h := Finset.card_insert_le ([] : Adr) (Y.image (pre true) ∪ Z.image (pre false))
  unfold batch
  omega

theorem batchY {ans : Lab} (absent : [] ∉ ans) (Y Z : Batch) (k n : ℕ) :
    Covers (Slice (Word (k+1) (n+1)) (batch Y Z) ans)
      (Slice (Word (k+1) n) Y (pre true ⁻¹' ans)) (pre true) := by
  rintro N R ⟨ag,U,w,rfl⟩
  have hn : [] ∉ N := fun a => absent ((ag [] (by simp [batch])).mp a)
  have inc : ∀ x ∈ Y, pre true x ∈ batch Y Z :=
    fun x h => Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
  cases w with
  | @yes _ _ C D t =>
    refine ⟨D \ (Y : Lab),⟨?_,_,?_,rfl⟩,?_⟩
    · exact fun x h => ag _ (inc x h)
    · rwa [Set.preimage_image_eq _ (one true)]
    · rintro x ⟨hx,ne⟩
      have m : x ∈ pre true '' D := by
        unfold reqY at hx
        split at hx
        · rcases hx with rfl|h
          · exact False.elim (ne (by simp [batch]))
          · exact h
        · exact hx
      obtain ⟨z,hz,rfl⟩ := m
      exact ⟨z,⟨hz,fun a => ne (inc z a)⟩,rfl⟩
  | no => exact False.elim (hn (by simp))

theorem batchN {ans : Lab} (present : [] ∈ ans) (Y Z : Batch) (k n : ℕ) :
    Covers (Slice (Word (k+1) (n+1)) (batch Y Z) ans)
      (Slice (Word k n) Z (pre false ⁻¹' ans)) (pre false) := by
  rintro N R ⟨ag,U,w,rfl⟩
  have hn : [] ∈ N := (ag [] (by simp [batch])).mpr present
  have inc : ∀ x ∈ Z, pre false x ∈ batch Y Z :=
    fun x h => Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
  cases w with
  | yes => simp [pre] at hn
  | @no _ _ C D t =>
    refine ⟨D \ (Z : Lab),⟨?_,_,?_,rfl⟩,?_⟩
    · exact fun x h => ag _ (inc x h)
    · have eqn : pre false ⁻¹' (insert [] (pre false '' C)) = C := by
        ext x
        simp [pre]
      rwa [eqn]
    · rintro x ⟨⟨y,hy,rfl⟩,ne⟩
      exact ⟨y,⟨hy,fun a => ne (inc y a)⟩,rfl⟩

theorem noBatch (w : Play p q A) (ans : Lab) : Play p q (Slice A ∅ ans) := by
  refine carry (e:=id) ?_ w
  rintro N R ⟨_,U,t,rfl⟩
  exact ⟨_,t,by simp⟩

theorem trivialCap (p q k n : ℕ) (z : k=0 ∨ n=0) : Canonical p q k n := by
  cases p with
  | zero => exact z
  | succ p =>
    rw [Canonical]
    refine ⟨0,?_⟩
    rcases z with rfl | rfl
    · cases n <;> simp [heavy]
    · simp [heavy]

theorem firstBatch (p q k n : ℕ) (prior : ∀ i h, Canonical p q i h → Play p q (Word i h)) :
    ∃ Q : Batch, Q.card ≤ heavy (Canonical p q) k n ∧
       ∀ ans, Play p q (Slice (Word k n) Q ans) := by
  induction n generalizing k with
  | zero => exact ⟨∅,by simp, noBatch (prior _ _ (trivialCap _ _ _ _ (Or.inr rfl)))⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨∅,by simp, noBatch (prior _ _ (trivialCap _ _ _ _ (Or.inl rfl)))⟩
    | succ k =>
      by_cases h : Canonical p q (k+1) (n+1)
      · exact ⟨∅,by simp,noBatch (prior _ _ h)⟩
      obtain ⟨Y,hy,ay⟩ := ih (k+1)
      obtain ⟨Z,hz,az⟩ := ih k
      refine ⟨batch Y Z,?_,?_⟩
      · rw [heavy,if_neg h]
        have := size Y Z
        omega
      · intro ans
        by_cases m : [] ∈ ans
        · exact carry (batchN m Y Z k n) (az _)
        · exact carry (batchY m Y Z k n) (ay _)

theorem suffixUpper (c : Canonical p b k n) : Play p b (Word k n) := by
  induction p generalizing k n b with
  | zero =>
    rw [Canonical] at c
    intro N R t x hx
    rcases c with rfl | rfl
    · cases t <;> simp at hx
    · cases t
      simp at hx
  | succ p ih =>
    rw [Canonical] at c
    obtain ⟨q,h⟩ := c
    obtain ⟨Q,l,w⟩ := firstBatch p q k n (fun _ _ t => ih t)
    exact ⟨Q,q,le_trans (Nat.add_le_add_right l _) h,w⟩

theorem exactBatches (p b k n : ℕ) :
    Play p b (Word k n) ↔ Canonical p b k n :=
  ⟨suffixLower,suffixUpper⟩

end Screening.Suffix
