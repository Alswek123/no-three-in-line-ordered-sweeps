import FourSets

/-! These sets obey the four designated line families. Other slopes are
unrestricted here. The six checked optima do not require an external solver. -/
namespace Prellberg.Four
open Conic

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def list22even : List Point :=
  [(0,0), (0,16), (1,5), (1,7), (2,10), (2,12), (3,15),
   (3,17), (4,6), (4,18), (5,17), (5,21), (6,0), (6,4),
   (7,1), (9,19), (10,2), (11,19), (12,2), (14,20), (15,1),
   (15,3), (16,18), (16,20), (17,3), (17,15), (18,6), (18,14),
   (19,9), (19,11), (20,4), (20,16), (21,5), (21,21)]

theorem exact22even : fourExact 22 0 34 :=
  ⟨fits list22even (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    upper (by decide) (Or.inl rfl) (by norm_num)⟩

def list23even : List Point :=
  [(0,6), (0,16), (1,9), (1,13), (2,2), (2,18), (3,5),
   (3,17), (4,18), (4,22), (5,3), (5,7), (6,0), (7,3),
   (7,17), (9,19), (10,22), (11,1), (11,19), (12,2), (13,5),
   (15,1), (15,21), (16,20), (17,15), (17,21), (18,0), (18,4),
   (19,7), (19,15), (20,4), (20,20), (21,9), (21,13), (22,6),
   (22,16)]

theorem exact23even : fourExact 23 0 36 :=
  ⟨fits list23even (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    upper (by decide) (Or.inl rfl) (by norm_num)⟩

def list23odd : List Point :=
  [(0,7), (0,15), (1,6), (1,8), (2,3), (2,19), (3,6),
   (3,14), (4,1), (4,21), (5,14), (5,16), (7,20), (7,22),
   (8,21), (9,2), (9,4), (11,0), (11,20), (13,0), (13,4),
   (14,1), (15,8), (15,18), (17,2), (17,22), (18,17), (18,19),
   (19,16), (19,18), (20,3), (20,5), (21,10), (21,12), (22,5),
   (22,17)]

theorem exact23odd : fourExact 23 1 36 :=
  ⟨fits list23odd (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    upper (by decide) (Or.inr rfl) (by norm_num)⟩

def list28even : List Point :=
  [(0,6), (0,18), (1,5), (1,11), (2,6), (2,20), (3,11),
   (3,13), (4,16), (4,24), (5,25), (5,27), (6,8), (6,22),
   (7,3), (7,23), (8,0), (9,7), (10,0), (10,2), (11,25),
   (12,24), (12,26), (17,1), (17,3), (18,26), (19,7), (19,21),
   (20,4), (20,20), (21,1), (21,27), (22,2), (22,4), (23,19),
   (23,23), (24,10), (24,22), (25,13), (25,19), (26,8), (26,16),
   (27,5), (27,21)]

theorem exact28even : fourExact 28 0 44 :=
  ⟨fits list28even (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    upper (by decide) (Or.inl rfl) (by norm_num)⟩

def list33odd : List Point :=
  [(0,21), (0,23), (1,6), (1,24), (2,15), (2,17), (3,10),
   (3,22), (4,7), (4,13), (5,4), (5,22), (6,9), (6,31),
   (7,0), (7,32), (8,23), (8,25), (9,0), (9,4), (10,1),
   (10,5), (11,30), (11,32), (16,3), (16,29), (18,3), (18,29),
   (19,28), (19,30), (22,1), (22,27), (23,6), (23,8), (24,11),
   (24,31), (25,2), (25,26), (26,7), (26,27), (27,2), (27,24),
   (28,9), (28,17), (29,26), (29,28), (30,5), (30,13), (31,8),
   (31,10), (32,21), (32,25)]

theorem exact33odd : fourExact 33 1 52 :=
  ⟨fits list33odd (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    upper (by decide) (Or.inr rfl) (by norm_num)⟩

def list40even : List Point :=
  [(0,10), (0,34), (1,9), (1,23), (2,26), (2,32), (3,17),
   (3,29), (4,16), (4,18), (5,3), (5,39), (6,12), (6,24),
   (7,5), (7,7), (8,4), (8,10), (9,29), (9,33), (11,37),
   (11,39), (12,28), (12,32), (14,0), (14,2), (15,7), (15,37),
   (16,0), (19,35), (20,8), (20,38), (22,4), (22,34), (23,1),
   (23,31), (24,2), (24,8), (26,20), (26,36), (29,1), (29,33),
   (30,6), (30,30), (31,5), (31,11), (32,36), (32,38), (33,27),
   (33,35), (34,6), (34,30), (35,3), (35,11), (36,16), (36,22),
   (37,19), (37,27), (38,12), (38,28), (39,9), (39,31)]

theorem exact40even : fourExact 40 0 62 :=
  ⟨fits list40even (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    upper40 (Or.inl rfl)⟩

#print axioms Prellberg.Four.exact22even
#print axioms Prellberg.Four.exact23even
#print axioms Prellberg.Four.exact23odd
#print axioms Prellberg.Four.exact28even
#print axioms Prellberg.Four.exact33odd
#print axioms Prellberg.Four.exact40even
end Prellberg.Four
