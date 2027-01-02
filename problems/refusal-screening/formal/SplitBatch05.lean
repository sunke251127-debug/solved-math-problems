import SplitMarks

/-! Kernel checks for successive subtrees. See SplitReplays for the complete partition. -/
namespace Screening.Split.Packet

open Marks
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem b41_12 : Passed (high (high (high (high (high (high (high (high (high (high (high (test .four true) .a) .a) .c) .c) .c) .c) .c) .d) .d) .d) .d) :=
  ⟨(s .d (s .d (c .a .c o (s .a o (s .a o (s .a o (s .a o (s .a o o)))))) (c .a .c o (c .a .d o (s .a
    o (s .a o (s .a o (e .a .c (s .a o (s .a o o)) o))))))) (c .a .c (e .a .d o o) (c .a .e (e .c
    .d o o) (s .a (e .b .c o o) (c .d .a (s .a (e .a .d o o) (c .a .e (s .a (e .a .d o o) (e .b .e
    o o)) (s .a (s .d o o) (s .a o o)))) (e .b .d (e .c .d (e .b .e o o) (e .b .e o o)) (e .b .e
    (e .d .e o o) o))))))), by decide +kernel⟩

theorem b50_1 : Passed (low (test .odd false) .a) :=
  ⟨(s .a k (s .a k (c .b .d (c .c .b (c .c .d (s .b o (e .b .d o (e .a .b o o))) (c .c .a (s .b o o)
    (s .c o o))) (c .c .d (e .b .d o (s .b o (e .b .c o (s .b o o)))) (s .c (s .b o (e .b .c o (s
    .b o o))) (s .c (e .b .c o (s .b o o)) (s .c (e .b .c o (s .b o o)) (e .b .d o o)))))) (s .b
    (c .b .c (s .b o o) (s .b (s .b o o) (s .b o (s .b o (s .b o o))))) (s .b (c .b .c o (s .b o
    (s .b o (s .b o (s .b o o))))) (s .b (c .b .c o (s .b o (s .b o (s .b o (s .b o o))))) (s .b
    (c .b .c o (s .b o (s .b o (s .b o (s .b o o))))) (c .c .d o (s .c o (s .c o (s .c o (s .c o
    o)))))))))))), by decide +kernel⟩

theorem b50_2 : Passed (low (high (test .odd false) .a) .a) :=
  ⟨(s .a k (c .b .d (c .c .b (s .c (e .b .c o (s .b o (s .b o (e .a .b o o)))) (e .c .d (e .b .d o o)
    (s .c o (s .c o (s .c o o))))) (c .c .d (e .b .d o (s .b o (s .b o (s .b o (e .b .c o o)))))
    (s .c (s .b o (s .b o (e .b .c o o))) (s .c (s .b o (e .b .c o (s .b o o))) (s .c (e .b .c o
    (s .b o o)) (e .b .d o o)))))) (s .b (c .b .c (s .b (e .a .b o o) (s .b o (s .b o o))) (s .b
    (s .b o (s .b o o)) (s .b (s .b o o) (s .b o (s .b o o))))) (s .b (c .b .c (s .b o (s .b o o))
    (s .b (s .b o o) (s .b o (s .b o (s .b o o))))) (s .b (c .b .c o (s .b o (s .b o (s .b o (s .b
    o o))))) (s .b (c .b .c o (s .b o (s .b o (s .b o (s .b o o))))) (c .c .d o (s .c o (s .c o (s
    .c o (s .c o o))))))))))), by decide +kernel⟩

theorem b50_3 : Passed (side (side (high (high (test .odd false) .a) .a) .e .c false) .c .d false) :=
  ⟨(s .d (s .c o (e .a .c (e .c .d o (s .c o (e .b .c o o))) o)) (s .d (e .a .c (e .c .d o (s .c o
    o)) o) (e .a .d (e .d .e (e .c .e o o) (s .d o (s .d o (s .d o o)))) (e .a .c (e .c .e o o) (e
    .a .d o o))))), by decide +kernel⟩

theorem b50_4 : Passed (side (side (high (high (test .odd false) .a) .a) .e .c false) .d .c true) :=
  ⟨(c .d .e (s .c (e .a .c (s .c o o) o) (e .a .c (e .c .e o (s .c o (s .c o (e .c .d o (s .c o
    o))))) (e .a .d o (e .a .c o o)))) (s .d (s .c (e .a .c o o) (e .a .c (s .c o (e .c .d o (s .c
    o o))) (e .a .d o (e .a .c o o)))) (s .d (e .a .c (s .c o (s .c o (e .c .d o o))) (e .a .d o
    (e .a .c o o))) (s .d (e .a .c (s .c o (e .c .d o o)) (e .a .d o (e .a .c o (s .a o o)))) (e
    .a .c (e .c .e o o) (e .a .d (e .b .d o o) (s .a o (e .a .c o (e .a .e o (s .a o o)))))))))), by decide +kernel⟩

theorem b50_5 : Passed (low (side (high (high (test .odd false) .a) .a) .c .e true) .c) :=
  ⟨(c .c .d (s .c (e .a .c (s .c o (e .b .c o o)) o) (e .a .c (s .c o (s .c o (s .c o o))) (e .a .d o
    (e .a .c o o)))) (s .c (s .c o (e .a .c (s .c o (s .c o o)) (e .a .c o o))) (s .c (e .a .c (s
    .c o (s .c o o)) (e .a .c o o)) (s .c (e .a .c (s .c o o) (e .a .c o (s .a o o))) (s .c (e .a
    .c o (s .a o (e .a .c o (s .a o o)))) (e .a .d o (e .a .c (e .b .c o o) (s .a o (s .a o (e .a
    .d o (s .a o (s .a o o)))))))))))), by decide +kernel⟩

theorem b50_6 : Passed (low (high (side (high (high (test .odd false) .a) .a) .c .e true) .c) .c) :=
  ⟨(c .c .d (s .c (e .a .c o o) (e .a .c (s .c o (s .c o o)) (e .a .d o (e .a .c o o)))) (s .c (e .a
    .c (s .c o (s .c o o)) (e .a .c o o)) (s .c (e .a .c (s .c o o) (e .a .c o (s .a o o))) (s .c
    (e .a .c o (s .a o (e .a .c o (s .a o o)))) (s .c (c .c .a (s .a o (s .a o (c .a .c o (s .a o
    o)))) o) (c .a .c (e .b .c o o) (c .a .d o (e .a .d o (s .a o (s .a o (s .a o o))))))))))), by decide +kernel⟩

theorem b50_7 : Passed (low (high (high (side (high (high (test .odd false) .a) .a) .c .e true) .c) .c) .c) :=
  ⟨(c .c .d (e .a .c (s .c o (s .c o o)) (e .a .d o (e .a .c o o))) (s .c (e .a .c (s .c o o) (e .a
    .c o (s .a o o))) (s .c (e .a .c o (s .a o (e .a .c o (s .a o o)))) (s .c (c .a .c o (c .c .a
    (s .c (s .a o (s .a o (s .a o o))) (c .a .c o (s .a o (s .a o o)))) o)) (s .c (c .a .c o (s .a
    o (c .c .a (s .a o (s .a o (s .a o (s .a o o)))) o))) (c .a .c (e .b .c o o) (c .a .d o (s .a
    o (c .a .d o (s .a o (s .a o (s .a o o)))))))))))), by decide +kernel⟩

theorem b50_8 : Passed (low (high (high (high (side (high (high (test .odd false) .a) .a) .c .e true) .c) .c) .c) .c) :=
  ⟨(c .c .d (e .a .c (s .c o o) (e .a .d o (e .a .c o (s .a o o)))) (s .c (e .a .c o (s .a o (e .a .c
    o (s .a o o)))) (s .c (c .a .c o (s .a o (c .a .c o (s .a o o)))) (s .c (c .a .c o (s .a o (c
    .c .a (s .a o (s .a o (s .a o (s .a o o)))) o))) (s .c (c .a .c o (s .a o (c .c .a (s .a o (s
    .a o (s .a o (s .a o (s .a o (s .a o o)))))) o))) (c .a .c (e .b .c o o) (c .a .d o (s .a o (c
    .d .a (s .a o (s .a o (s .a o (s .a o (s .a o o))))) o))))))))), by decide +kernel⟩

theorem b50_9 : Passed (side (high (high (high (high (side (high (high (test .odd false) .a) .a) .c .e true) .c) .c) .c) .c) .e .d false) :=
  ⟨(e .a .d o (e .a .c o (s .a o (e .a .e o (e .a .d o (s .a o o)))))), by decide +kernel⟩

end Screening.Split.Packet
