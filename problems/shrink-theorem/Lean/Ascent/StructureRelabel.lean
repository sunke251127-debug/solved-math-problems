import Ascent.StructureCounts
import Mathlib.Data.Finset.Sort

namespace Ascent

/-- The running ascent bound, starting just after a known last letter. -/
def WithinBound (last upper : Nat) : List Nat → Prop
  | [] => True
  | x::s => x ≤ upper ∧ WithinBound x (upper + (if last < x then 1 else 0)) s

theorem ascentWord_append_iff {p : List Nat} (hn : p ≠ []) (s : List Nat) :
    AscentWord (p ++ s) ↔ AscentWord p ∧ WithinBound (p.getLastD 0) (cap p) s := by
  induction s generalizing p with
  | nil => simp [WithinBound]
  | cons x s ih =>
    have hn' : p ++ [x] ≠ [] := by simp
    have hc : cap (p ++ [x]) = cap p + (if p.getLastD 0 < x then 1 else 0) := by
      simp [cap, hn, ascents_append_singleton p x hn, Nat.add_right_comm]
    rw [show p ++ x :: s = (p ++ [x]) ++ s by simp, ih hn', ascentWord_snoc_iff, hc]
    simp [WithinBound, and_assoc]

theorem avoidsABA_map_iff {f : Nat → Nat} (hf : StrictMono f) (w : List Nat) :
    AvoidsABA (w.map f) ↔ AvoidsABA w := by
  constructor
  · intro h x y hxy hw
    exact h (f x) (f y) (hf hxy) (by simpa using hw.map f)
  · intro h a c hac hw
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (hw.subset (show a ∈ [a,c,a] by simp))
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp (hw.subset (show c ∈ [f x,c,f x] by simp))
    obtain ⟨v,hv,he⟩ := List.sublist_map_iff.mp hw
    have he' : [x,y,x] = v := List.map_injective_iff.mpr hf.injective he
    exact h x y (hf.lt_iff_lt.mp hac) (he' ▸ hv)

/-- Decode the smaller labels in increasing order, then use consecutive labels from M onward. -/
noncomputable def recordLabel (S : Finset Nat) (M i : Nat) : Nat :=
  if h : i < S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else M+(i-S.card)

theorem recordLabel_strictMono {S : Finset Nat} {M : Nat} (hS : ∀ x ∈ S, x < M) :
    StrictMono (recordLabel S M) := by
  intro i j hij
  by_cases hi : i < S.card
  · by_cases hj : j < S.card
    · simp only [recordLabel, dif_pos hi, dif_pos hj]
      exact (S.orderEmbOfFin rfl).strictMono (show (⟨i,hi⟩ : Fin S.card) < ⟨j,hj⟩ from hij)
    · simp only [recordLabel, dif_pos hi, dif_neg hj]
      have hlt := hS _ (S.orderEmbOfFin_mem rfl ⟨i,hi⟩)
      omega
  · have hj : ¬ j < S.card := by omega
    simp only [recordLabel,dif_neg hi,dif_neg hj]
    omega

@[simp] theorem recordLabel_high (S : Finset Nat) (M d : Nat) :
    recordLabel S M (S.card+d) = M+d := by simp [recordLabel]

theorem recordLabel_range (S : Finset Nat) (M x : Nat) :
    x ∈ Set.range (recordLabel S M) ↔ x ∈ S ∨ M ≤ x := by
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i < S.card
    · left
      simp [recordLabel,hi]
    · right
      simp [recordLabel,hi]
  · rintro (hx | hx)
    · have hr : x ∈ Set.range (S.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
      obtain ⟨i,rfl⟩ := hr
      exact ⟨i.val, by simp [recordLabel,i.isLt]⟩
    · exact ⟨S.card + (x-M), by rw [recordLabel_high]; omega⟩

theorem withinBound_recordLabel {S : Finset Nat} {M : Nat} (hS : ∀ x ∈ S, x < M)
    (s : List Nat) (last e : Nat) :
    WithinBound (recordLabel S M last) (M+e) (s.map (recordLabel S M)) ↔
      WithinBound last (S.card+e) s := by
  have hMono := recordLabel_strictMono hS
  induction s generalizing last e with
  | nil => rfl
  | cons x s ih =>
    have hle : recordLabel S M x ≤ M+e ↔ x ≤ S.card+e := by
      rw [← recordLabel_high S M e]
      exact hMono.le_iff_le
    simp only [List.map_cons, WithinBound, hMono.lt_iff_lt, hle, Nat.add_assoc, ih]

theorem exists_map_iff {f : Nat → Nat} (s : List Nat) :
    (∃ v : List Nat, v.map f = s) ↔ ∀ x ∈ s, x ∈ Set.range f := by
  constructor
  · rintro ⟨v,rfl⟩ x hx
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hx
    exact ⟨i,hi⟩
  · induction s with
    | nil => exact fun _ => ⟨[],rfl⟩
    | cons a s ih =>
      intro h
      obtain ⟨i,hi⟩ := h a (by simp)
      obtain ⟨u,hu⟩ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      exact ⟨i::u, by simp [hi,hu]⟩

/-- Once a strict record has been read, the canonical suffix language has just two parameters. -/
def CanonicalSuffix (b e : Nat) (w : List Nat) : Prop :=
  AvoidsABA (b::w) ∧ WithinBound b (b+e) w

/-- Every actual continuation has exactly one order-preserving encoding, preserving its length.
    Conversely, every canonical continuation with parameters (b,e) decodes to a legal continuation. -/
theorem record_suffix_bijection {p : List Nat} {M e : Nat} (h1 : 1 ∈ p)
    (hM : ∀ x ∈ 0::p, x < M) (hp : Avoids (0::p))
    (hW : AscentWord ((0::p) ++ [M])) (hcap : cap ((0::p) ++ [M]) = M+e)
    (s : List Nat) :
    let S := smallerAvailable M (0::p).toFinset
    (AscentWord ((0::p) ++ M::s) ∧ Avoids ((0::p) ++ M::s)) ↔
      ∃! v : List Nat, CanonicalSuffix S.card e v ∧ v.map (recordLabel S M) = s := by
  let S := smallerAvailable M (0::p).toFinset
  change _ ↔ ∃! v, CanonicalSuffix S.card e v ∧ v.map (recordLabel S M) = s
  have hSmall : ∀ x ∈ S, x < M := fun _ hx =>
    (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hx).1).2
  have hmono := recordLabel_strictMono hSmall
  have hr (x : Nat) : x ∈ Set.range (recordLabel S M) ↔ x ∉ 0::p := by
    rw [recordLabel_range]
    constructor
    · rintro (h | h)
      · exact fun hp => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hp)
      · exact fun hp => (Nat.not_lt.mpr h) (hM x hp)
    · intro hx
      by_cases h : M ≤ x
      · exact Or.inr h
      · have hx0 : x ≠ 0 := fun he => hx (by simp [he])
        have hx1 : x ≠ 1 := fun he => hx (by simp [he,h1])
        left
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩, by simpa using hx⟩
  have hrecord : recordLabel S M S.card = M := by simpa using recordLabel_high S M 0
  have bound (y : List Nat) :
      AscentWord ((0::p) ++ M::y) ↔ WithinBound M (M+e) y := by
    rw [show (0::p) ++ M::y = ((0::p) ++ [M]) ++ y by simp,
      ascentWord_append_iff (by simp)]
    have hlast (u : List Nat) : (u ++ [M]).getLastD 0 = M := by simp
    rw [hcap, hlast, and_iff_right hW]
  have canonical (v : List Nat) :
      CanonicalSuffix S.card e v ↔
        AvoidsABA (M :: v.map (recordLabel S M)) ∧ WithinBound M (M+e) (v.map (recordLabel S M)) := by
    have hA := avoidsABA_map_iff hmono (S.card::v)
    have hB := withinBound_recordLabel hSmall v S.card e
    simp only [List.map_cons, hrecord] at hA hB
    exact and_congr hA.symm hB.symm
  rw [bound, avoids_record_iff h1 hM]
  constructor
  · rintro ⟨hb,_,ha,hd⟩
    obtain ⟨v,hv⟩ := (exists_map_iff s).mpr (fun x hx =>
      (hr x).mpr (fun hm => hd x hm (List.mem_cons_of_mem _ hx)))
    refine ⟨v,⟨(canonical v).mpr (by simpa [hv] using And.intro ha hb),hv⟩,?_⟩
    intro y hy
    exact List.map_injective_iff.mpr hmono.injective (hy.2.trans hv.symm)
  · rintro ⟨v,⟨hc,rfl⟩,_⟩
    obtain ⟨ha,hb⟩ := (canonical v).mp hc
    refine ⟨hb,hp,ha,?_⟩
    intro x hx hy
    rcases List.mem_cons.mp hy with he | he
    · exact (Nat.ne_of_lt (hM x hx)) he
    · obtain ⟨i,_,hi⟩ := List.mem_map.mp he
      exact (hr x).mp ⟨i,hi⟩ hx

/-- At every fixed length, the canonical words and actual continuations are equivalent types. -/
noncomputable def recordSuffixEquiv {p : List Nat} {M e : Nat} (h1 : 1 ∈ p)
    (hM : ∀ x ∈ 0::p, x < M) (hp : Avoids (0::p))
    (hW : AscentWord ((0::p) ++ [M])) (hcap : cap ((0::p) ++ [M]) = M+e)
    (n : Nat) :
    {v : List Nat // CanonicalSuffix (smallerAvailable M (0::p).toFinset).card e v ∧ v.length = n} ≃
      {s : List Nat // (AscentWord ((0::p) ++ M::s) ∧ Avoids ((0::p) ++ M::s)) ∧ s.length = n} := by
  let S := smallerAvailable M (0::p).toFinset
  have hSmall : ∀ x ∈ S, x < M := fun _ hx =>
    (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hx).1).2
  have hinj := List.map_injective_iff.mpr (recordLabel_strictMono hSmall).injective
  let decode : {v : List Nat // CanonicalSuffix S.card e v ∧ v.length = n} →
      {s : List Nat // (AscentWord ((0::p) ++ M::s) ∧ Avoids ((0::p) ++ M::s)) ∧ s.length = n} :=
    fun v => ⟨v.val.map (recordLabel S M),
      (record_suffix_bijection h1 hM hp hW hcap _).mpr
        ⟨v.val,⟨v.prop.1,rfl⟩,fun _ hy => hinj hy.2⟩,
      by simpa using v.prop.2⟩
  apply Equiv.ofBijective decode
  constructor
  · intro x y h
    exact Subtype.ext (hinj (congrArg Subtype.val h))
  · intro s
    obtain ⟨v,⟨hv,hm⟩,_⟩ := (record_suffix_bijection h1 hM hp hW hcap _).mp s.prop.1
    refine ⟨⟨v,hv,?_⟩, Subtype.ext hm⟩
    simpa [← hm] using s.prop.2

end Ascent
