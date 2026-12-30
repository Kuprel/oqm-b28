import RayBlend

/-!
# A finite family for 3 free bits
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
namespace Theory.KitaevCut.Products.Rays
open _root_.Theory.KitaevCut.Products Matrix
noncomputable section

def rays3 : Fin 17 → Vec 3 :=
  ![Sum.elim (Sum.elim (Sum.elim (fun _ => 1) (fun _ => 0)) (Sum.elim (fun _ => 0) (fun _ => 0))) (Sum.elim (Sum.elim (fun _ => 0) (fun _ => 0)) (Sum.elim (fun _ => 0) (fun _ => 0))),
    Sum.elim (Sum.elim (Sum.elim (fun _ => 1) (fun _ => 1)) (Sum.elim (fun _ => 0) (fun _ => 0))) (Sum.elim (Sum.elim (fun _ => 0) (fun _ => 0)) (Sum.elim (fun _ => 0) (fun _ => 0))),
    Sum.elim (Sum.elim (Sum.elim (fun _ => 1) (fun _ => 1)) (Sum.elim (fun _ => 1) (fun _ => 1))) (Sum.elim (Sum.elim (fun _ => 0) (fun _ => 0)) (Sum.elim (fun _ => 0) (fun _ => 0))),
    Sum.elim (Sum.elim (Sum.elim (fun _ => 1) (fun _ => 1)) (Sum.elim (fun _ => 1) (fun _ => 1))) (Sum.elim (Sum.elim (fun _ => 1) (fun _ => 1)) (Sum.elim (fun _ => 1) (fun _ => 1))),
    Sum.elim (Sum.elim (Sum.elim (fun _ => 24) (fun _ => 13)) (Sum.elim (fun _ => 1) (fun _ => 17))) (Sum.elim (Sum.elim (fun _ => 5) (fun _ => 5)) (Sum.elim (fun _ => 5) (fun _ => 5))),
    Sum.elim (Sum.elim (Sum.elim (fun _ => 24) (fun _ => 13)) (Sum.elim (fun _ => 17) (fun _ => 1))) (Sum.elim (Sum.elim (fun _ => 5) (fun _ => 5)) (Sum.elim (fun _ => 5) (fun _ => 5))),
    Sum.elim (Sum.elim (Sum.elim (fun _ => 24) (fun _ => 13)) (Sum.elim (fun _ => 9) (fun _ => 9))) (Sum.elim (Sum.elim (fun _ => -1) (fun _ => 11)) (Sum.elim (fun _ => -1) (fun _ => 11))),
    Sum.elim (Sum.elim (Sum.elim (fun _ => 24) (fun _ => 13)) (Sum.elim (fun _ => 9) (fun _ => 9))) (Sum.elim (Sum.elim (fun _ => 11) (fun _ => -1)) (Sum.elim (fun _ => 11) (fun _ => -1))),
    Sum.elim (Sum.elim (Sum.elim (fun _ => 24) (fun _ => 13)) (Sum.elim (fun _ => 9) (fun _ => 9))) (Sum.elim (Sum.elim (fun _ => -1) (fun _ => -1)) (Sum.elim (fun _ => 11) (fun _ => 11))),
    Sum.elim (Sum.elim (Sum.elim (fun _ => 24) (fun _ => 13)) (Sum.elim (fun _ => 9) (fun _ => 9))) (Sum.elim (Sum.elim (fun _ => 11) (fun _ => 11)) (Sum.elim (fun _ => -1) (fun _ => -1))),
    Sum.elim (Sum.elim (Sum.elim (fun _ => 24) (fun _ => 13)) (Sum.elim (fun _ => 9) (fun _ => 9))) (Sum.elim (Sum.elim (fun _ => -1) (fun _ => 11)) (Sum.elim (fun _ => 11) (fun _ => -1))),
    Sum.elim (Sum.elim (Sum.elim (fun _ => 24) (fun _ => 13)) (Sum.elim (fun _ => 9) (fun _ => 9))) (Sum.elim (Sum.elim (fun _ => 11) (fun _ => -1)) (Sum.elim (fun _ => -1) (fun _ => 11))),
    Sum.elim (Sum.elim (Sum.elim (fun _ => 8) (fun _ => 1)) (Sum.elim (fun _ => 0) (fun _ => 1))) (Sum.elim (Sum.elim (fun _ => 0) (fun _ => 0)) (Sum.elim (fun _ => 1) (fun _ => 0))),
    Sum.elim (Sum.elim (Sum.elim (fun _ => 11) (fun _ => 9)) (Sum.elim (fun _ => 9) (fun _ => 7))) (Sum.elim (Sum.elim (fun _ => 9) (fun _ => 7)) (Sum.elim (fun _ => 7) (fun _ => 5))),
    Sum.elim (Sum.elim (Sum.elim (fun _ => 67) (fun _ => 14)) (Sum.elim (fun _ => 2) (fun _ => 12))) (Sum.elim (Sum.elim (fun _ => 0) (fun _ => 2)) (Sum.elim (fun _ => 12) (fun _ => 2))),
    Sum.elim (Sum.elim (Sum.elim (fun _ => 111) (fun _ => 79)) (Sum.elim (fun _ => 79) (fun _ => 55))) (Sum.elim (Sum.elim (fun _ => 75) (fun _ => 51)) (Sum.elim (fun _ => 51) (fun _ => 35))),
    Sum.elim (Sum.elim (Sum.elim (fun _ => 574) (fun _ => 155)) (Sum.elim (fun _ => 38) (fun _ => 119))) (Sum.elim (Sum.elim (fun _ => 6) (fun _ => 32)) (Sum.elim (fun _ => 119) (fun _ => 30)))]

def weightsA3 : Fin 17 → Witness 17 :=
  ![(1, [(12,0)]),
    (1, [(12,1)]),
    (1, [(12,2)]),
    (1, [(12,3)]),
    (1, [(8,4), (4,5)]),
    (1, [(4,4), (8,5)]),
    (1, [(8,10), (4,11)]),
    (1, [(4,10), (8,11)]),
    (1, [(8,8), (4,9)]),
    (1, [(4,8), (8,9)]),
    (1, [(4,6), (8,10)]),
    (1, [(4,7), (8,11)]),
    (345, [(17808,0), (876,1), (192,2), (118,6), (1,8), (1,11), (1404,12), (12,13)]),
    (2655, [(6552,1), (6648,2), (129912,3), (12,5), (1802,6), (1786,11), (384,12), (10716,13)]),
    (1641, [(574458,0), (55632,1), (5172,2), (6136,6), (126,8), (860,10), (7212,14), (270,15)]),
    (1467, [(3552,1), (23088,2), (375624,3), (2952,4), (11104,6), (3280,8), (11080,11), (7836,15)]),
    (18255, [(45768501,0), (6543792,1), (507366,2), (649871,6), (13128,8), (110074,10), (44307,15), (86148,16)])]

def weightsB3 : Fin 17 → Witness 17 :=
  ![(1, [(2,12)]),
    (60, [(108,0), (672,1), (12,2), (11,8), (1,9)]),
    (4, [(5,0), (4,1), (44,2), (3,3), (1,5)]),
    (1, [(2,13)]),
    (24, [(2313,0), (612,1), (555,3), (197,4), (26,5), (30,7), (2,9), (54,10)]),
    (528, [(7248,1), (10680,2), (4440,3), (667,4), (5353,5), (2068,7), (44,9), (220,11)]),
    (240, [(3816,0), (6864,1), (4584,2), (150,4), (340,6), (20,9), (1907,10), (1207,11)]),
    (24, [(1857,0), (228,1), (723,3), (57,5), (45,6), (203,7), (2,9), (26,11)]),
    (1032, [(39984,1), (7008,2), (1302,5), (2400,7), (8361,8), (457,9), (2744,10), (6384,12)]),
    (552, [(35652,0), (8004,2), (84,5), (894,7), (505,8), (4435,9), (598,11), (3192,13)]),
    (48, [(2460,0), (120,2), (300,3), (30,4), (28,7), (92,8), (529,10), (101,11)]),
    (528, [(12048,1), (696,2), (2520,3), (1254,5), (2420,7), (1100,9), (111,10), (3851,11)]),
    (1, [(2,14)]),
    (1, [(2,15)]),
    (1, [(2,16)]),
    (978, [(63243,0), (516,1), (24546,2), (7020,5), (6659,7), (4051,9), (4005,11), (13413,15)]),
    (49281, [(11233320,1), (3170166,2), (6862068,3), (157005,5), (164995,7), (289141,8), (422689,10), (775704,16)])]

theorem first3 : equal (rays3 0) (Pi.single (vac 3) 1) = true := by decide +kernel

theorem closed3 : allRows (closedTest rays3 (left 3) (right 3) weightsA3 weightsB3) = true := by
  decide +kernel

theorem pairs3 : allRows (pairTest rays3 (gap 3)) = true := by decide +kernel

theorem certificate3 : Certificate rays3 :=
  certify rays3 (left 3) (right 3) (gap 3) weightsA3 weightsB3
    rfl rfl rfl first3 closed3 pairs3

theorem every_word3 : Words 3 := words_of_certificate certificate3

end
end Theory.KitaevCut.Products.Rays
