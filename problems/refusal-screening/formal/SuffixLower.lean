import SuffixGame
/-!
The embeddings below project a true query protocol onto the smaller task
left by any first batch, with arbitrary signs fixed on a prefix. No
assumption that the batch starts at the root is used.
-/
namespace Screening.Suffix
open Screening.Universal
open scoped Classical

def Fits (k h n : ℕ) (Q : Batch) (e : Adr → Adr) :=
  Function.Injective e ∧ ∀ N R, Word k h N R →
    (∀ x ∈ N, e x ∉ Q) ∧ ∃ S, Word k n (e '' N) S ∧ ∀ x ∈ R, e x ∈ S ∧ e x ∉ Q

variable {k n h p b q : ℕ} {e f : Adr → Adr} {Q : Batch}

theorem zeroFit (k n : ℕ) (Q : Batch) : Fits k 0 n Q id := by
  refine ⟨Function.injective_id,?_⟩
  intro N R word
  cases word
  obtain ⟨R,h,_⟩ := positive k n
  rw [Set.image_empty]
  exact ⟨by simp,R,h,by simp⟩

theorem voidFit (h n : ℕ) (Q : Batch) : Fits 0 h n Q id := by
  refine ⟨Function.injective_id,?_⟩
  intro N R word
  obtain ⟨S,t,_⟩ := positive 0 n
  cases word <;> rw [Set.image_empty] <;> exact ⟨by simp,S,t,by simp⟩

theorem skip (subtree : Fits (k+1) h n (descend Q true) e) :
    Fits (k+1) h (n+1) Q (pre true ∘ e) := by
  obtain ⟨inj,t⟩ := subtree
  refine ⟨(one true).comp inj,?_⟩
  intro N R word
  obtain ⟨a,S,w,c⟩ := t N R word
  have out := Word.yes w
  rw [Set.image_image] at out
  refine ⟨fun x hx hq => a x hx (in_pull.mpr hq),_,out,?_⟩
  intro x hx
  obtain ⟨y,z⟩ := c x hx
  exact ⟨subsetY _ _ ⟨_,y,rfl⟩,fun u => z (in_pull.mpr u)⟩

def join (e f : Adr → Adr) : Adr → Adr
  | [] => []
  | true :: x => true :: e x
  | false :: x => false :: f x

theorem joinInj (a : Function.Injective e) (b : Function.Injective f) :
    Function.Injective (join e f) := by
  rintro (_|⟨_|_,x⟩) (_|⟨_|_,y⟩) t <;> simp [join,a.eq_iff,b.eq_iff] at t ⊢ <;> assumption

theorem joinY (e f : Adr → Adr) (N : Lab) :
    join e f '' (pre true '' N) = pre true '' (e '' N) := by
  rw [Set.image_image,Set.image_image]
  rfl

theorem joinN (e f : Adr → Adr) (N : Lab) :
    join e f '' insert [] (pre false '' N) = insert [] (pre false '' (f '' N)) := by
  rw [Set.image_insert_eq,Set.image_image,Set.image_image]
  rfl

theorem combine (root : [] ∉ Q) (left : Fits (k+1) h n (descend Q true) e)
    (right : Fits k h n (descend Q false) f) :
    Fits (k+1) (h+1) (n+1) Q (join e f) := by
  obtain ⟨le,L⟩ := left
  obtain ⟨ri,R⟩ := right
  refine ⟨joinInj le ri,?_⟩
  intro N S w
  cases w with
  | @yes _ _ A B t =>
    obtain ⟨c,U,g,v⟩ := L A B t
    rw [joinY]
    refine ⟨?_,_,Word.yes g,?_⟩
    · rintro _ ⟨x,hx,rfl⟩ m
      exact c x hx (in_pull.mpr m)
    · have a : ∀ x ∈ pre true '' B, join e f x ∈ reqY (e '' A) U ∧ join e f x ∉ Q := by
        rintro _ ⟨x,hx,rfl⟩
        obtain ⟨i,j⟩ := v x hx
        exact ⟨subsetY _ _ ⟨e x,i,rfl⟩,fun u => j (in_pull.mpr u)⟩
      intro x hx
      by_cases d : A=∅
      · rw [reqY,if_pos d] at hx
        rcases hx with h0|h0
        · subst x
          exact ⟨by simp [join,reqY,d],root⟩
        · exact a x h0
      · rw [reqY,if_neg d] at hx
        exact a x hx
  | @no j _ A B t =>
    obtain ⟨c,U,g,v⟩ := R A B t
    rw [joinN]
    refine ⟨?_,_,Word.no g,?_⟩
    · rintro x (rfl|⟨y,hy,rfl⟩) m
      · exact root m
      · exact c y hy (in_pull.mpr m)
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨i,j⟩ := v x hx
      exact ⟨⟨f x,i,rfl⟩,fun u => j (in_pull.mpr u)⟩

theorem embed (hgt : h ≤ remH k n (mask Q)) : ∃ e, Fits k h n Q e := by
  induction n generalizing k h Q with
  | zero =>
    simp [remH] at hgt
    subst h
    exact ⟨_,zeroFit ..⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨_,voidFit ..⟩
    | succ k =>
      by_cases a : h ≤ remH (k+1) n (mask (descend Q true))
      · obtain ⟨e,w⟩ := ih a
        exact ⟨_,skip w⟩
      rw [maskSide] at a
      rw [remH] at hgt
      split at hgt
      · contradiction
      rename_i hn
      have empty : [] ∉ Q := by simpa [mask] using hn
      cases h with
      | zero => exact ⟨_,zeroFit ..⟩
      | succ h =>
        have l : h ≤ remH (k+1) n (mask (descend Q true)) := by rw [maskSide]; omega
        obtain ⟨e,w⟩ := ih l
        cases k with
        | zero => exact ⟨_,combine empty w (voidFit ..)⟩
        | succ k =>
          have r : h ≤ remH (k+1) n (mask (descend Q false)) := by
            rw [maskSide]
            simp only [Nat.succ_ne_zero,↓reduceIte] at hgt
            omega
          obtain ⟨f,u⟩ := ih r
          exact ⟨_,combine empty w u⟩

theorem mapsFit (a : Fits k h n Q e) : Maps (Word k h) (Slice (Word k n) Q ∅) e ∅ := by
  intro N R w
  obtain ⟨c,U,v,t⟩ := a.2 _ _ w
  rw [Set.empty_union]
  refine ⟨U \ (Q : Lab),⟨?_,U,v,rfl⟩,?_⟩
  · intro x hx
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact False.elim (c _ hz hx)
    · simp
  · rintro _ ⟨y,hy,rfl⟩
    exact t _ hy

theorem goodAfter (ih : ∀ a h, Play p q (Word a h) → Relaxed p q a h)
    (w : ∀ ans, Play p q (Slice (Word k n) Q ans)) :
    Good (Relaxed p q) k n (mask Q) := by
  induction n generalizing k Q with
  | zero => simp [Good]
  | succ n ind =>
    cases k with
    | zero => simp [Good]
    | succ k =>
      rw [Good]
      obtain ⟨e,u⟩ := embed (le_refl (remH (k+1) (n+1) (mask Q)))
      refine ⟨ih _ _ (project (mapsFit u) u.1 (w ∅)),?_,?_⟩
      · rw [← maskSide]
        exact ind fun ans => project (sliced (mapY k n) Q (one _) ans) (one _) (w _)
      · cases k with
        | zero => cases n <;> simp [Good]
        | succ k =>
          rw [← maskSide]
          exact ind fun ans => project (sliced (mapN k n) Q (one _) ans) (one _) (w _)

theorem necessary (win : Play p b (Word k n)) : Relaxed p b k n := by
  induction p generalizing k n b with
  | zero =>
    rw [Relaxed]
    obtain ⟨R,h,t⟩ := positive k n
    by_cases x : k=0
    · exact Or.inl x
    by_cases y : n=0
    · exact Or.inr y
    exact False.elim (win _ _ h [] (t (by omega) (by omega)))
  | succ p ih =>
    obtain ⟨Q,q,hq,w⟩ := win
    rw [Relaxed]
    refine ⟨q,mask Q,le_trans (Nat.add_le_add_right (totalPaid k n Q) _) hq,?_⟩
    exact goodAfter (fun _ _ a => ih a) w

theorem suffixLower (win : Play p b (Word k n)) : Canonical p b k n :=
  noSpeculationGain _ _ _ _ (necessary win)
end Screening.Suffix
