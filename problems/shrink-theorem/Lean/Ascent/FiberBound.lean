import Ascent.Fibers
import Ascent.Layouts

namespace Ascent
namespace RunPartition

def labels {w} (d : RunPartition w) := flags ∅ d.qs.flatten
def lengths {w} (d : RunPartition w) := d.qs.map List.length
def code {w} (d : RunPartition w) := Layout.encode d.p d.labels d.lengths

theorem lengths_sum {w} (d : RunPartition w) : d.lengths.sum = d.qs.flatten.length := by
  simp [lengths,List.length_flatten]

theorem lengths_pos {w} (d : RunPartition w) : ∀ L ∈ d.lengths, 0 < L := by
  intro L h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  exact List.length_pos_iff.mpr (d.nonempty q hq)

theorem labels_length {w} (d : RunPartition w) : d.labels.length = d.lengths.sum := by
  simp [labels,flags_length,d.lengths_sum]

theorem code_length {w} (d : RunPartition w) : d.code.length = w.length := by
  rw [code,Layout.encode_length _ _ _ d.labels_length, d.labels_length,d.lengths_sum]
  conv_rhs => rw [d.whole, List.length_append]

theorem same_layout {u v} (d : RunPartition u) (e : RunPartition v) (he : d.code = e.code) :
    d.p = e.p ∧ d.labels = e.labels ∧ d.lengths = e.lengths :=
  Layout.encode_inj d.binary e.binary d.lengths_pos e.lengths_pos d.labels_length e.labels_length he

theorem distinct_count {w} (d : RunPartition w) :
    w.toFinset.card = 2 + d.labels.countP Prod.fst := by
  have hd : Disjoint d.p.toFinset d.qs.flatten.toFinset := by
    apply Finset.disjoint_left.mpr
    intro x hp hq
    have := d.binary x (by simpa using hp)
    have := d.tailLabels x (by simpa using hq)
    omega
  have hf := flag_count_prefix ∅ d.qs.flatten []
  simp only [List.append_nil,Finset.sdiff_empty] at hf
  rw [List.take_of_length_le (by rw [flags_length])] at hf
  change w.toFinset.card = 2 + (flags ∅ d.qs.flatten).countP Prod.fst
  conv_lhs => rw [d.whole]
  rw [List.toFinset_append,Finset.card_union_of_disjoint hd,hf,d.headLabels]
  simp

def budget (w : List Nat) := w.length - w.toFinset.card + 4

theorem fits {w} (d : RunPartition w) (ha : AscentWord w) (hf : Avoids w) :
    RunCode.Fits (budget w) (plans d.p.length d.labels d.labels d.lengths) d.p w := by
  have H := fits_runs d.p [] d.qs (budget w) d.binary d.tailLabels d.strict
    (by simpa using d.avoids) (by simpa [← d.whole] using ha) (by simpa [← d.whole] using hf)
    (by simpa [budget] using d.widthBound)
  simpa [labels,lengths,← d.whole] using H

end RunPartition

def binBound (n t : Nat) := ((t+2)*(t+4)+n).choose (n-t-2)

theorem same_code_bound {v : List Nat} (d : RunPartition v) (F : Finset (List Nat))
    (hF : ∀ w ∈ F, w.length = v.length ∧ AscentWord w ∧ Avoids w ∧
      ∃ e : RunPartition w, e.code = d.code) :
    F.card ≤ binBound v.length (v.length - v.toFinset.card) := by
  let rs := plans d.p.length d.labels d.labels d.lengths
  have H : ∀ w ∈ F, RunCode.Fits (RunPartition.budget v) rs d.p w := by
    intro w hw
    obtain ⟨hl,ha,hf,e,he⟩ := hF w hw
    obtain ⟨hp,hb,hs⟩ := e.same_layout d he
    have hdist : w.toFinset.card = v.toFinset.card := by rw [e.distinct_count,d.distinct_count,hb]
    simpa [rs,RunPartition.budget,hl,hdist,hp,hb,hs] using e.fits ha hf
  have bnd := RunCode.card_family_le_choose F H
  have hlen : rs.length = d.qs.length := by
    have h := congrArg List.length (plan_lengths d.p.length d.labels d.labels d.lengths)
    simpa [rs,RunPartition.lengths] using h
  have hcount := plan_fresh d.p.length d.labels d.labels d.lengths d.labels_length.symm
  have hd := d.distinct_count
  have hle : v.toFinset.card ≤ v.length := List.toFinset_card_le _
  have hs : d.labels.countP Prod.fst = v.length - (v.length - v.toFinset.card) - 2 := by omega
  change F.card ≤ _ at bnd
  apply bnd.trans
  change _ ≤ Nat.choose _ _
  rw [show (rs.map RunCode.Plan.newCount).sum = _ from hcount,hs]
  apply Nat.choose_le_choose
  rw [hlen,show rs.map RunCode.Plan.len = _ from plan_lengths _ _ _ _,d.lengths_sum]
  have htail : d.qs.flatten.length ≤ v.length := by
    have h := congrArg List.length d.whole
    simp only [List.length_append] at h
    omega
  dsimp [RunPartition.budget,binBound]
  rw [Nat.mul_comm (v.length-v.toFinset.card+2)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ d.runBound) htail

end Ascent
