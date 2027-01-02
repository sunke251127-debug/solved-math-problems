import SplitMarks

/-! Kernel checks for successive subtrees. See SplitReplays for the complete partition. -/
namespace Screening.Split.Packet

open Marks
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem b51_57 : Passed (side (high (high (high (low (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .d) .d) .d) .c .e true) :=
  ⟨(s .c (s .c (e .a .c o (e .a .c o o)) (e .a .d o (e .a .c o (s .a o (e .a .d o o))))) (c .a .d o
    (e .a .c (e .b .c (e .b .d o (s .b o o)) (e .b .d (e .c .d o (s .c o o)) (s .b (s .b o o) o)))
    (e .a .e (e .b .d o (s .b o o)) (e .a .e (e .b .d o (s .b o o)) (s .b (s .a o (s .a o o)) (e
    .b .d (s .a o (s .a o o)) (s .a o (s .a o o))))))))), by decide +kernel⟩

theorem b51_58 : Passed (low (low (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .d) :=
  ⟨(c .c .d (s .c (e .a .c o o) (e .a .c (s .c o o) (e .a .d o (e .a .c o o)))) (s .c (e .a .c (s .c
    o o) (e .a .c o o)) (s .c (e .a .c o (e .a .c o o)) (s .c (e .a .c o (s .a o (e .a .c o o)))
    (s .c (e .a .c o (s .a o (e .a .c o (s .a o (s .a o o))))) (c .a .c (e .b .c o o) (e .a .d o
    (s .a o (s .a o (e .a .d o (s .a o (s .a o o)))))))))))), by decide +kernel⟩

theorem b51_59 : Passed (low (high (low (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .d) .d) :=
  ⟨(c .c .d (e .a .c o (e .a .d o (e .a .c o o))) (s .c (e .a .c o (e .a .c o o)) (s .c (e .a .c o (e
    .a .c o (s .a o o))) (s .c (e .a .c o (s .a o (e .a .c o (s .a o o)))) (c .a .c (e .b .c o (s
    .b o o)) (e .a .d o (s .a o (e .a .d o (s .a o (s .a o (s .a o o))))))))))), by decide +kernel⟩

theorem b51_60 : Passed (side (high (high (low (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .d) .d) .e .c false) :=
  ⟨(c .d .e (e .a .c o (e .a .d o (e .a .e o (e .a .c o (e .a .d o o))))) (s .d (e .a .c o (e .a .d o
    (s .a o (e .a .c o (e .a .d o o))))) (s .d (e .a .c o (e .a .d o (s .a o (s .a o (e .a .c o (e
    .a .d o o)))))) (e .a .e o (e .a .c o (e .a .d o (s .a o (s .a o (s .a o (e .a .c o (e .a .e o
    o))))))))))), by decide +kernel⟩

theorem b51_61 : Passed (side (high (high (low (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .d) .d) .c .e true) :=
  ⟨(s .c (s .c (e .a .c o (e .a .c o (e .a .b o o))) (s .c (e .a .c o (e .a .c o (e .a .b o o))) (e
    .a .d o (e .a .c o (s .a o (s .a o (e .a .d o o))))))) (s .c (s .c (e .a .c o (e .a .c o (s .a
    o o))) (e .a .d o (e .a .c o (s .a o (e .a .d o (e .a .b o o)))))) (c .a .d o (c .a .e (e .b
    .c o o) (s .a (e .a .b o o) (c .c .a (c .a .e (e .b .d o o) (e .b .d (s .a o o) (s .a o o)))
    (e .b .c (e .b .d (s .c o o) (s .c o o)) (e .b .d (e .c .d o o) o)))))))), by decide +kernel⟩

theorem b51_62 : Passed (low (low (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .d) :=
  ⟨(c .c .d (e .a .c (s .c o o) (e .a .d o (e .a .c o o))) (s .c (e .a .c o (e .a .c o o)) (s .c (e
    .a .c o (s .a o (e .a .c o o))) (s .c (e .a .c o (s .a o (e .a .c o (s .a o (s .a o o))))) (s
    .c (c .a .c o (s .a o (c .c .a (s .a o (s .a o (s .a o o))) o))) (c .a .c (e .b .c o o) (c .a
    .d o (s .a o (s .a o (s .a o (e .a .d o (s .a o (s .a o o))))))))))))), by decide +kernel⟩

theorem b51_63 : Passed (side (high (low (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .d) .e .c false) :=
  ⟨(c .d .e (e .a .c o (e .a .d o (e .a .e o (e .a .c o (e .a .d o o))))) (s .d (e .a .c o (e .a .d o
    (s .a o (e .a .c o (e .a .d o o))))) (s .d (e .a .c o (e .a .d o (s .a o (s .a o (e .a .c o (e
    .a .d o o)))))) (s .d (e .a .c o (e .a .d o (s .a o (s .a o (s .a o (e .a .c o (e .a .d o
    o))))))) (e .a .e o (e .a .c o (e .a .d o (s .a o (s .a o (s .a o (s .a o (e .a .c o (e .a .e
    o o))))))))))))), by decide +kernel⟩

theorem b51_64 : Passed (low (side (high (low (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .d) .c .e true) .c) :=
  ⟨(s .c (e .a .c o (e .a .c o (e .a .b o o))) (s .c (e .a .c o (e .a .c o (s .a o (e .a .b o o))))
    (s .c (e .a .c o (s .a o (e .a .c o (e .a .b o o)))) (e .a .c o (e .a .d o (s .a o (s .a o (s
    .a o (e .a .d o o))))))))), by decide +kernel⟩

theorem b51_65 : Passed (high (side (high (low (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .d) .c .e true) .c) :=
  ⟨(s .c (s .c (e .a .c o (s .a o (e .a .c o (s .a o o)))) (s .c (e .a .c o (s .a o (e .a .c o (s .a
    o o)))) (e .a .d o (s .a o (e .a .c o (s .a o (e .a .d o (e .a .b o o)))))))) (s .c (s .c (e
    .a .c o (s .a o (s .a o (e .a .c o (s .a o o))))) (e .a .d o (s .a o (s .a o (e .a .c o (s .a
    o (e .a .d o o))))))) (c .a .d o (c .a .e (e .b .c o o) (s .a (e .a .b o o) (c .c .a (c .a .e
    (e .b .d o o) (c .a .d (e .b .d o o) (s .a o o))) (e .b .c (e .b .d o o) (e .b .d (e .c .d o
    o) o)))))))), by decide +kernel⟩

theorem b51_66 : Passed (side (side (high (high (high (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .c) .c) .f .d false) .f .e false) :=
  ⟨(e .a .d o (e .a .c o (e .a .e o (e .a .d o (e .a .f o (e .a .e o (s .a o o))))))), by decide +kernel⟩

end Screening.Split.Packet
