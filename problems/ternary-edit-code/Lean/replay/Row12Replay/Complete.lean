import EditCode.Row12Covers
import EditCode.Prefix13.P166_12
import EditCode.Prefix13.P256_12
import EditCode.Prefix13.P265_12
import EditCode.Prefix13.P346_12
import EditCode.Prefix13.P355_12
import Row12Replay.P364
import EditCode.Prefix13.P436_12
import Row12Replay.P445
import Row12Replay.P454
import Row12Replay.P463
import EditCode.Prefix13.P526_12
import Row12Replay.P535
import Row12Replay.P544
import Row12Replay.P553
import EditCode.Prefix13.P562_12
import EditCode.Prefix13.P616_12
import EditCode.Prefix13.P625_12
import EditCode.Prefix13.P634_12
import Row12Replay.P643
import EditCode.Prefix13.P652_12
import EditCode.Prefix13.P661_12

namespace Row12Replay
open EditCode

private theorem all_shapes : ∀ q ∈ SplitSections.shapes, Row12.ShapeExcluded q.1 q.2.1 q.2.2 := by
  intro q h
  have list : SplitSections.shapes = [(1,6,6), (2,5,6), (2,6,5), (3,4,6), (3,5,5), (3,6,4), (4,3,6), (4,4,5), (4,5,4), (4,6,3), (5,2,6), (5,3,5), (5,4,4), (5,5,3), (5,6,2), (6,1,6), (6,2,5), (6,3,4), (6,4,3), (6,5,2), (6,6,1)] := by decide +kernel
  rw [list] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl SplitSections.Native.p166_12
  · exact Or.inl SplitSections.Native.p256_12
  · exact Or.inl SplitSections.Native.p265_12
  · exact Or.inl SplitSections.Native.p346_12
  · exact Or.inl SplitSections.Native.p355_12
  · exact Row12Replay.P364
  · exact Or.inl SplitSections.Native.p436_12
  · exact Row12Replay.P445
  · exact Row12Replay.P454
  · exact Row12Replay.P463
  · exact Or.inl SplitSections.Native.p526_12
  · exact Row12Replay.P535
  · exact Row12Replay.P544
  · exact Row12Replay.P553
  · exact Or.inl SplitSections.Native.p562_12
  · exact Or.inl SplitSections.Native.p616_12
  · exact Or.inl SplitSections.Native.p625_12
  · exact Or.inl SplitSections.Native.p634_12
  · exact Row12Replay.P643
  · exact Or.inl SplitSections.Native.p652_12
  · exact Or.inl SplitSections.Native.p661_12

theorem mixed : Double13.ImpossibleRows 13 12 11 := Row12.impossible_of_shapes all_shapes

end Row12Replay
