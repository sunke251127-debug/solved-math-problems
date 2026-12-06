import Ascent.BlockShapesLabels
import Ascent.RecordCount
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Ascent
namespace CompactRecords

open BlockInsertion

theorem coefficient_bounds {d l k : Nat} (h : coefficient d l k ≠ 0) :
    l ≤ 2*d+1 ∧ k ≤ d := by
  rw [coefficient_eq_card] at h
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hs,hl,hk⟩ := mem_shapeSet.mp hw
  simpa [hl,hk] using shape_bounds hs

def used (b : Nat) (u : List Nat) := (u.toFinset.erase b).card

noncomputable def shortBlocks (b i : Nat) :=
  (lowBlocks b i).filter (fun u => (b::u).IsChain (· ≠ ·))

noncomputable def fiber (b i d k : Nat) :=
  (shortBlocks b i).filter (fun u => (used b u, ascents (b::u)) = (d,k))

private theorem mem_short {b i : Nat} {u : List Nat} :
    u ∈ shortBlocks b i ↔ u.length=i ∧ (∀ x ∈ u, x ≤ b) ∧ AvoidsABA (b::u) ∧ (b::u).IsChain (· ≠ ·) := by
  rw [shortBlocks,Finset.mem_filter,mem_lowBlocks]
  tauto

theorem fiber_card (b i d k : Nat) : (fiber b i d k).card =
    b.choose d * coefficient d (i+1) k := by
  let T := Finset.range b
  have hT : ∀ x ∈ T, x < b := fun _ hx => Finset.mem_range.mp hx
  have image : (fiber b i d k).image (List.cons b) =
      (T.powersetCard d).biUnion (fun S => labelledSet S b (i+1) k) := by
    ext w
    constructor
    · intro hw
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hlo,hstat⟩ := Finset.mem_filter.mp hu
      obtain ⟨hl,hmax,ha,hc⟩ := mem_short.mp hlo
      obtain ⟨hd,hk⟩ := Prod.mk.inj hstat
      let S := u.toFinset.erase b
      have hsub : S ⊆ T := by
        intro x hx
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx
        have := hmax x (List.mem_toFinset.mp hm)
        exact Finset.mem_range.mpr (by omega)
      refine Finset.mem_biUnion.mpr ⟨S,Finset.mem_powersetCard.mpr ⟨hsub,hd⟩,
        (mem_labelledSet (fun x hx => hT x (hsub hx))).mpr ⟨⟨rfl,?_,hc,ha⟩,by simp [hl],hk⟩⟩
      intro x
      simp only [List.mem_cons,S,Finset.mem_erase,List.mem_toFinset]
      tauto
    · intro hw
      obtain ⟨S,hS,hw⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨hsub,hd⟩ := Finset.mem_powersetCard.mp hS
      have hlt : ∀ x ∈ S, x < b := fun x hx => hT x (hsub hx)
      obtain ⟨hh,hl,hk⟩ := (mem_labelledSet hlt).mp hw
      cases w with
      | nil => simpa using hh.head
      | cons a u =>
        have ha : a = b := by simpa using hh.head
        subst a
        have he : u.toFinset.erase b = S := by
          ext x
          have hs := hh.support x
          by_cases hx : x = b
          · have hn : x ∉ S := fun h => by have := hlt x h; omega
            simp [hx] at hn ⊢
            exact hn
          · simpa [hx] using hs
        refine Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨mem_short.mpr
          ⟨by simpa using hl,?_,hh.avoids,hh.compact⟩,?_⟩,rfl⟩
        · intro x hx
          rcases (hh.support x).mp (List.mem_cons_of_mem _ hx) with h | h
          · exact Nat.le_of_lt (hlt x h)
          · omega
        · simp [used,he,hd,hk]
  have h := congrArg Finset.card image
  rw [Finset.card_image_of_injective _ (by intro x y he; exact (List.cons.inj he).2),
    block_fiber_count hT] at h
  simpa [T] using h

/-- Sum any function of the two block statistics without enumerating any block words. -/
theorem group_blocks (b i : Nat) (f : Nat → Nat → Nat) :
    (∑ u ∈ lowBlocks b i, if (b::u).IsChain (· ≠ ·) then f (used b u) (ascents (b::u)) else 0) =
      ∑ d ∈ Finset.range (b+1), ∑ k ∈ Finset.range (b+1),
        b.choose d * coefficient d (i+1) k * f d k := by
  let stats (u : List Nat) := (used b u,ascents (b::u))
  let R := (Finset.range (b+1)).product (Finset.range (b+1))
  have hmap : ∀ u ∈ shortBlocks b i, stats u ∈ R := by
    intro u hu
    obtain ⟨_,hmax,ha,_⟩ := mem_short.mp hu
    have sub : u.toFinset.erase b ⊆ Finset.range b := by
      intro x hx
      obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
      have := hmax x (List.mem_toFinset.mp hx)
      exact Finset.mem_range.mpr (by omega)
    have hd : used b u ≤ b := by simpa [used] using Finset.card_le_card sub
    have hk := block_ascents_le_lower_count ha hmax
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hd),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hk.trans hd))⟩
  have he := Finset.sum_fiberwise_of_maps_to' hmap (fun p => f p.1 p.2)
  calc
    _ = ∑ u ∈ shortBlocks b i, f (stats u).1 (stats u).2 := by
      simp only [shortBlocks, Finset.sum_filter, stats]
    _ = ∑ p ∈ R, (fiber b i p.1 p.2).card * f p.1 p.2 := by
      simpa [stats,fiber] using he.symm
    _ = _ := by simp [R,Finset.sum_product,fiber_card]

noncomputable def count (L b e : Nat) : Nat :=
  ((recordWords L b e).filter (fun u => (b::u).IsChain (· ≠ ·))).card

/-- The compressed coefficient at an actual record, in terms of the original
    ascent bound and the original two four-term subsequence predicates. -/
theorem actual_count {p : List Nat} {M e : Nat} (h1 : 1 ∈ p)
    (hM : ∀ x ∈ 0::p, x < M) (hp : Avoids (0::p))
    (hW : AscentWord ((0::p) ++ [M])) (hcap : cap ((0::p) ++ [M]) = M+e)
    (L : Nat) :
    Nat.card {s : List Nat // (AscentWord ((0::p) ++ M::s) ∧ Avoids ((0::p) ++ M::s))
      ∧ s.length = L ∧ (M::s).IsChain (· ≠ ·)} =
      count L (smallerAvailable M (0::p).toFinset).card e := by
  let S := smallerAvailable M (0::p).toFinset
  let f := recordLabel S M
  let D := (recordWords L S.card e).filter (fun v => (S.card::v).IsChain (· ≠ ·))
  have hs : ∀ x ∈ S, x < M := fun _ hx => (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hx).1).2
  have hm : StrictMono f := recordLabel_strictMono hs
  have inj := List.map_injective_iff.mpr hm.injective
  have hf : f S.card = M := by simpa [f] using recordLabel_high S M 0
  have hchain (v : List Nat) : (M::v.map f).IsChain (· ≠ ·) ↔ (S.card::v).IsChain (· ≠ ·) := by
    have he := List.isChain_map (R := fun x y : Nat => x ≠ y) (l := S.card::v) f
    simpa [hf,hm.injective.eq_iff] using he
  let decode : ↥D → {s : List Nat // (AscentWord ((0::p) ++ M::s) ∧ Avoids ((0::p) ++ M::s))
      ∧ s.length = L ∧ (M::s).IsChain (· ≠ ·)} := fun v => ⟨v.val.map f, by
    obtain ⟨hv,hc⟩ := Finset.mem_filter.mp v.prop
    obtain ⟨hl,ha⟩ := (mem_recordWords _ _ _ _).mp hv
    exact ⟨(record_suffix_bijection h1 hM hp hW hcap _).mpr
      ⟨v.val,⟨ha,rfl⟩,fun _ hy => inj hy.2⟩,by simpa using hl,(hchain _).mpr hc⟩⟩
  have bij : Function.Bijective decode := by
    constructor
    · intro x y h
      exact Subtype.ext (inj (congrArg Subtype.val h))
    · intro s
      obtain ⟨v,⟨hv,he⟩,_⟩ := (record_suffix_bijection h1 hM hp hW hcap _).mp s.prop.1
      have hl : v.length = L := by simpa [← he] using s.prop.2.1
      have hc : (S.card::v).IsChain (· ≠ ·) := (hchain _).mp (he ▸ s.prop.2.2)
      refine ⟨⟨v,Finset.mem_filter.mpr ⟨(mem_recordWords ..).mpr ⟨hl,hv⟩,hc⟩⟩,Subtype.ext he⟩
  have h := Nat.card_congr (Equiv.ofBijective decode bij).symm
  exact h.trans (by change Nat.card ↥D = D.card; simp)

private theorem compact_jump {b j : Nat} {u v : List Nat} (hu : ∀ x ∈ u, x ≤ b) :
    let S := nextAlphabet b (j+1) u
    let M := b+(j+1)
    (b :: (u ++ M::v.map (recordLabel S M))).IsChain (· ≠ ·) ↔
      (b::u).IsChain (· ≠ ·) ∧ (S.card::v).IsChain (· ≠ ·) := by
  let S := nextAlphabet b (j+1) u
  let M := b+(j+1)
  let f := recordLabel S M
  change ((b::u) ++ M::v.map f).IsChain (· ≠ ·) ↔ _
  have hm : StrictMono f := recordLabel_strictMono (fun _ hx => Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1)
  have hM : f S.card = M := by simpa [f] using recordLabel_high S M 0
  have hbridge : ∀ x ∈ (b::u).getLast?, x ≠ M := by
    intro x hx
    rcases List.mem_cons.mp (List.mem_of_mem_getLast? hx) with he | he
    · dsimp [M]; omega
    · have := hu x he
      dsimp [M]; omega
  have hleft : ((b::u) ++ [M]).IsChain (· ≠ ·) ↔ (b::u).IsChain (· ≠ ·) := by
    rw [List.isChain_append]
    refine ⟨And.left, fun h => ⟨h,by simp,?_⟩⟩
    intro x hx y hy
    have he : y = M := by simpa [eq_comm] using hy
    exact he ▸ hbridge x hx
  have hright : (M::v.map f).IsChain (· ≠ ·) ↔ (S.card::v).IsChain (· ≠ ·) := by
    have he := List.isChain_map (R := fun x y : Nat => x ≠ y) (l := S.card::v) f
    simpa [hM,hm.injective.eq_iff] using he
  rw [List.isChain_split,hleft,hright]

/-- Coefficient recurrence for the compressed finite transfer matrix. L counts letters
    after the current record, so a block of length i+1 occupies exactly one factor X^(i+1). -/
theorem count_step (L b e : Nat) :
    count L b e =
      (∑ d ∈ Finset.range (b+1), ∑ k ∈ Finset.range (b+1), b.choose d * coefficient d (L+1) k) +
      ∑ i ∈ Finset.range L, ∑ d ∈ Finset.range (b+1), ∑ k ∈ Finset.range (b+1),
        b.choose d * coefficient d (i+1) k * ∑ j ∈ Finset.range (e+k),
          count (L-(i+1)) (b-d+j) (e+k+1-(j+1)) := by
  rw [count,Finset.card_filter,record_sum_step]
  congr 1
  · simpa using group_blocks b L (fun _ _ => 1)
  · apply Finset.sum_congr rfl
    intro i _
    rw [← group_blocks b i (fun d k => ∑ j ∈ Finset.range (e+k),
      count (L-(i+1)) (b-d+j) (e+k+1-(j+1)))]
    apply Finset.sum_congr rfl
    intro u hu
    have hlow := (mem_lowBlocks.mp hu).2.1
    by_cases hc : (b::u).IsChain (· ≠ ·)
    · simp only [if_pos hc]
      apply Finset.sum_congr rfl
      intro j _
      have hd : (nextAlphabet b (j+1) u).card = b-used b u+j := by
        simpa [used] using nextAlphabet_card (j := j+1) (by omega) hlow
      simp only [compact_jump hlow,hc,true_and,count,Finset.card_filter,hd]
    · simp [compact_jump hlow,hc]

end CompactRecords
end Ascent
