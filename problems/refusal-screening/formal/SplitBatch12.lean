import SplitMarks

/-! Kernel checks for successive subtrees. See SplitReplays for the complete partition. -/
namespace Screening.Split.Packet

open Marks
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem b51_67 : Passed (low (side (side (high (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .f .d false) .e .f true) .e) :=
  ⟨(e .a .d o (e .a .c o (e .a .e o (s .a o (e .a .d o (e .a .e o (s .a o o))))))), by decide +kernel⟩

theorem b51_68 : Passed (low (high (side (side (high (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .f .d false) .e .f true) .e) .e) :=
  ⟨(e .a .d o (e .a .e o (e .a .c o (s .a o (e .a .d o (s .a o (e .a .e o (s .a o o)))))))), by decide +kernel⟩

theorem b51_69 : Passed (low (high (high (side (side (high (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .f .d false) .e .f true) .e) .e) .e) :=
  ⟨(e .a .d o (e .a .e o (e .a .c o (s .a o (s .a o (e .a .d o (s .a o (e .a .e o (s .a o o))))))))), by decide +kernel⟩

theorem b51_70 : Passed (low (high (high (high (side (side (high (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .f .d false) .e .f true) .e) .e) .e) .e) :=
  ⟨(e .a .e o (e .a .d o (e .a .c o (s .a o (s .a o (s .a o (e .a .d o (s .a o (e .a .e o (s .a o
    o)))))))))), by decide +kernel⟩

theorem b51_71 : Passed (high (high (high (high (side (side (high (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .f .d false) .e .f true) .e) .e) .e) .e) :=
  ⟨(c .a .c o (e .a .f o (e .a .d o (e .a .e o (s .a o (s .a o (s .a o (e .a .d o (s .a o (e .a .f o
    (s .a o o))))))))))), by decide +kernel⟩

theorem b51_72 : Passed (low (side (high (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .d .f true) .d) :=
  ⟨(s .d (e .a .c o (e .a .d o (s .a o (e .a .d o (s .a o o))))) (s .d (e .a .d o (e .a .c o (s .a o
    (e .a .d o (s .a o (s .a o o)))))) (s .d (e .a .d o (e .a .c o (s .a o (e .a .d o (s .a o (s
    .a o (s .a o o))))))) (s .d (e .a .d o (s .a o (e .a .c o (s .a o (e .a .d o (s .a o (s .a o
    (s .a o o)))))))) (s .a o (e .a .e o (e .a .c o (e .a .d o (s .a o (s .a o (s .a o (e .a .e o
    (s .a o (s .a o o)))))))))))))), by decide +kernel⟩

theorem b51_73 : Passed (low (high (side (high (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .d .f true) .d) .d) :=
  ⟨(s .d (e .a .d o (e .a .c o (s .a o (s .a o (e .a .d o (s .a o (s .a o o))))))) (s .d (e .a .d o
    (e .a .c o (s .a o (s .a o (e .a .d o (s .a o (s .a o (s .a o o)))))))) (s .d (c .a .c o (e .a
    .d o (s .a o (e .a .d o (s .a o (e .a .c (s .a o (s .a o (s .a o o))) o)))))) (c .a .c o (e .a
    .e o (e .a .d o (s .a o (s .a o (e .a .e o (e .a .c (s .a o (s .a o (s .a o o))) (e .a .b o
    o))))))))))), by decide +kernel⟩

theorem b51_74 : Passed (low (high (high (side (high (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .d .f true) .d) .d) .d) :=
  ⟨(s .d (c .a .c o (e .a .d o (s .a o (s .a o (e .a .d o (s .a o (s .a o o))))))) (s .d (c .a .c o
    (e .a .d o (s .a o (s .a o (e .a .d o (s .a o (e .a .c (s .a o (s .a o o)) o))))))) (c .a .c o
    (e .a .e o (s .a o (e .a .d o (s .a o (s .a o (e .a .e o (e .a .c (s .a o (s .a o (s .a o o)))
    o)))))))))), by decide +kernel⟩

theorem b51_75 : Passed (low (high (high (high (side (high (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .d .f true) .d) .d) .d) .d) :=
  ⟨(s .d (c .a .c o (c .a .d o (s .a o (s .a o (s .a o (e .a .d o (s .a o (s .a o o)))))))) (c .a .c
    o (e .a .e o (s .a o (e .a .d o (s .a o (s .a o (e .a .e o (s .a o (s .a o (s .a o
    o))))))))))), by decide +kernel⟩

theorem b51_76 : Passed (side (high (high (high (high (side (high (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .d .f true) .d) .d) .d) .d) .c .a false) :=
  ⟨(e .a .d o o), by decide +kernel⟩

theorem b51_77 : Passed (side (side (high (high (high (high (side (high (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .d .f true) .d) .d) .d) .d) .a .c true) .e .a false) :=
  ⟨(e .c .d o o), by decide +kernel⟩

theorem b51_78 : Passed (side (side (side (high (high (high (high (side (high (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .d .f true) .d) .d) .d) .d) .a .c true) .a .e true) .f .a false) :=
  ⟨(e .c .d (e .b .d o o) o), by decide +kernel⟩

theorem b51_79 : Passed (side (side (side (side (high (high (high (high (side (high (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .d .f true) .d) .d) .d) .d) .a .c true) .a .e true) .a .f true) .a .d false) :=
  ⟨(c .a .f (e .b .e o o) (c .a .d (s .a (e .a .d o o) (s .a (e .a .d o o) (s .a (e .a .d o o) (e .b
    .e o o)))) (s .a (s .c o o) (s .a o o)))), by decide +kernel⟩

end Screening.Split.Packet
