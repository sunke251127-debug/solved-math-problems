import EditCode.FixedSection

namespace EditCode.FixedSection

/-- A finite certificate for a case with specified present and absent words.
    The domain proof checks every one of the 729 inputs, in numerical order. -/
structure Certificate where
  core : List Word
  except : List Word
  denominator : Nat
  bags : List Bag
  blocks : List (List (Word × Word))

/-- Five-bit selector `i` names the proposed blocker `core[i]`; an
    out-of-range selector asks for the word's coloring credits instead. -/
def decodeBlock (core : List Word) : Nat → Nat → Nat → List (Word × Word)
  | _, 0, _ => []
  | start, count+1, selectors =>
    let w : Word := Fin.ofNat 729 start
    (w, (core[selectors % 32]?).getD w) ::
      decodeBlock core (start+1) count (selectors / 32)

def Certificate.verify (p : Certificate) : Bool :=
  decide (p.blocks.flatten.map Prod.fst = List.finRange 729) &&
  p.blocks.all (fun b => b.all (checkEntry p.core p.except p.bags p.denominator)) &&
  p.bags.all (fun b => decide (b.words.Pairwise (fun x y => close x y = true))) &&
  decide (capacity p.bags < p.denominator * 36)

theorem Certificate.verify_of_parts (p : Certificate)
    (hd : p.blocks.flatten.map Prod.fst = List.finRange 729)
    (ht : p.blocks.all (fun b => b.all (checkEntry p.core p.except p.bags p.denominator)) = true)
    (hb : p.bags.all (fun b => decide (b.words.Pairwise (fun x y => close x y = true))) = true)
    (hk : capacity p.bags < p.denominator * 36) : p.verify = true := by
  simp [Certificate.verify, hd, ht, hb, hk]

theorem Certificate.upper (p : Certificate) (ok : p.verify = true)
    {c : List Word} (hc : ValidCode c)
    (hin : ∀ a ∈ p.core, a ∈ c) (hout : ∀ a ∈ p.except, a ∉ c) :
    c.length ≤ 35 := by
  simp only [Certificate.verify, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨hd, ht⟩, hb⟩, hk⟩
  exact upper_of_table _ _ _ _ _ _ hd (List.all_eq_true.mp ht)
    (fun b hm => of_decide_eq_true (List.all_eq_true.mp hb b hm)) hk hc hin hout

/-- Most sections have one certificate. Two sections need a pivot, giving
    one certificate with the pivot excluded and another with the pivot fixed. -/
inductive SectionCase where
  | direct (p : Certificate)
  | pivot (w : Word) (absent present : Certificate)

def SectionCase.core : SectionCase → List Word
  | .direct p => p.core
  | .pivot _ p _ => p.core

def SectionCase.verify : SectionCase → Bool
  | .direct p => decide (p.except = []) && p.verify
  | .pivot w p q => decide (p.except = [w]) && decide (q.core = p.core ++ [w]) &&
      decide (q.except = []) && p.verify && q.verify

theorem SectionCase.upper (s : SectionCase) (ok : s.verify = true)
    {c : List Word} (hc : ValidCode c) (hin : ∀ a ∈ s.core, a ∈ c) : c.length ≤ 35 := by
  cases s with
  | direct p =>
    simp only [SectionCase.verify, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact p.upper ok.2 hc hin (by simp [ok.1])
  | pivot w p q =>
    simp only [SectionCase.verify, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with ⟨⟨⟨⟨hno, hyes⟩, hzero⟩, hp⟩, hq⟩
    change ∀ a ∈ p.core, a ∈ c at hin
    by_cases hw : w ∈ c
    · apply q.upper hq hc _ (by simp [hzero])
      intro a ha
      rw [hyes] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hin a ha
      · obtain rfl := List.mem_singleton.mp ha
        exact hw
    · exact p.upper hp hc hin (by simpa [hno] using hw)

end EditCode.FixedSection
