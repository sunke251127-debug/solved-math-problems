import BookFields

/-! Two levels of classification. A frame retains the complete weighted incidence relation. Its much shorter key consists of a multiset and one bit. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

abbrev Frame := List ℕ × Ledger
abbrev Fingerprint := Multiset (ℕ × ℕ) × Bool

def decorated (w : List ℕ) (L : Ledger) : List (ℕ × ℕ) :=
  (List.range w.length).map fun i => (atSize w i, degree i L)

def flag (w : List ℕ) (L : Ledger) : Bool :=
  L.any fun s =>
    (s.any fun p => atSize w p.1 == 5) &&
    (s.any fun p => atSize w p.1 == 10 && degree p.1 L == 1)

def key (u : Frame) : Fingerprint :=
  ((decorated u.1 u.2 : Multiset (ℕ × ℕ)),flag u.1 u.2)

def rename (p : List ℕ) (i : ℕ) := p[i]?.getD 0

def rekey (p : List ℕ) (b : Stub) :=
  b.map (fun v => (rename p v.1,v.2))

def lawful (w p : List ℕ) : Prop :=
  ∀ i ∈ List.range w.length, rename p i < w.length ∧
    atSize w (rename p i)=atSize w i ∧
    ∃ j ∈ List.range w.length, rename p j=i

instance instLawful (w p : List ℕ) : Decidable (lawful w p) := by
  unfold lawful
  infer_instance

abbrev Step := Ledger × Ledger × List ℕ

def good (rows : List Frame) (w : List ℕ) (x : Step) :=
  (w,x.2.1) ∈ rows ∧ lawful w x.2.2 ∧
    stack x.2.1=(stack x.1).map (rekey x.2.2)

instance instGood (rows : List Frame) (w : List ℕ) (x : Step) :
    Decidable (good rows w x) := by
  unfold good
  infer_instance

def checked (rows : List Frame) (w : List ℕ) (n : ℕ) (z : List Step) :=
  (allBooks w n).filter (select w)=z.map Prod.fst ∧ ∀ x ∈ z, good rows w x

instance instChecked (rows : List Frame) (w : List ℕ) (n : ℕ) (z : List Step) :
    Decidable (checked rows w n z) := by
  unfold checked
  infer_instance

end Hex.Honey.Books
