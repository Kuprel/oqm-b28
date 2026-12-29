import FieldLayout

/-! The integer tests for the run estimate with two six-bit end windows. -/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Cert
open Finset Block Window
namespace RawN
variable (r : RawN) (d : Layout)

def fieldL : List Tm := bds (Int.mul r.C r.C) r.gn r.gd r.mm 1 2 ++ [
  idT (Int.mul (Int.mul r.C (r.sq 1)) r.c1),
  th (Int.mul r.C (r.sq 1)) (2^6) 53 52 d.Fa,
  th (Int.neg (r.sq 1)) (2^6) 104 103 r.Ya,
  lP 2 (th (Int.neg (Int.mul r.C (r.sq 1))) (2^4) 52 51 r.SL)]
def fieldR : List Tm := bds (Int.mul r.C r.C) r.gn r.gd r.mm 3 4 ++ [
  idT (Int.mul (Int.mul r.C (r.sq 1)) (Int.sub r.c2 r.C)),
  lP 2 (th (Int.mul r.C (r.sq 1)) (2^6) 53 52 d.Fb),
  lP 2 (th (Int.neg (r.sq 1)) (2^6) 104 103 r.Yb),
  th (Int.mul r.C (r.sq 1)) (2^4) 52 51 r.SR]

structure FieldGood : Prop where
  D0 : 0 < r.D
  K9 : 9 ≤ r.K
  C0 : 0 < r.C
  ten : Ten 21 (4+1) 256 17 320 81 16 r.Rc r.Lc r.Uc
  rows : Rows 21 (4+1) 256 17 320 81 r.Rc r.Lc r.Uc r.RR r.LL r.E1 r.E2
  u0 : ∀ x < 2^5, iM 320 81 r.Uc 12 x = if x = 0 then 2^80 else 0
  u1 : ∀ x < 2^5, iM 320 81 r.Uc 13 x = if x = 1 then 2^80 else 0
  z0 : ∀ q < 2, ∀ o < 21, iM 256 17 r.Rc 12 (2*o+q) = if q = 0 ∧ o = 12 then 2^16 else 0
  z1 : ∀ q < 2, ∀ o < 21, iM 256 17 r.Rc 13 (2*o+q) = if q = 0 ∧ o = 13 then 2^16 else 0
  fp : FamPos 21 12 (4+1) 256 17 320 81 r.Rc r.Uc
  pN : ∀ α < 4*21, ∀ β < 4*21, 0 ≤ iM 14 13 r.N α β ∧ (iM 14 13 r.N α β ≠ 0 → 12 ≤ α%(2*21)/2 ∧ 12 ≤ β%(2*21)/2)
  cN : ∀ v < 4, ∀ q < 2, ∀ j < 12+1, cover 21 12 (4+1) 256 17 320 81 16 8 12 14 13 r.gn r.gd r.Rc r.Uc r.N ij (v+2^(12+2)*q) j = true
  ends : d.Fits r
  bot : Ok 320 (2^6) r.bot
  left : Ok 320 (2^5) r.left
  right : Ok 320 (2^5) r.right
  sl : Ok 192 (2^6) (r.fieldL d)
  sr : Ok 192 (2^8) (r.fieldR d)
  lev : ∀ k < r.K, Ok 256 84 (r.lev k)
  lcl : ∀ k < r.K, Ok 256 42 (r.tCL k)
  lcr : ∀ k < r.K, Ok 256 42 (r.tCR k)

variable {r d}
noncomputable def fieldSmall (G : r.FieldGood d) :
    FieldSmall (fam G.ten) 3 1 r.K 9 12 2 r.ε (r.C/2^44) (r.νq/2^44) (r.dν/2^44) (r.νq/2^44) (r.c1/2^44) (r.c2/2^44) := by
  have D1 : (0:ℝ) < r.D := by exact_mod_cast G.D0
  have g1 := gn_eq G.D0
  have g2 := gd_eq (r := r)
  exact {
  z := 12
  a := 13
  hz := by norm_num
  ha := by norm_num
  hne := by norm_num
  S := Cert.mk 72 71 44 r.S
  SL := Cert.mk 52 51 44 r.SL
  SR := Cert.mk 52 51 44 r.SR
  Λl := Layout.normalized r.C r.La
  Λr := Layout.normalized r.C r.Lb
  NN := fun α β => (iM 14 13 r.N α β : ℝ)/((r.gd:ℤ):ℝ)
  P := fun k => Cert.mk 92 91 44 (r.P k)
  R := fun k => Cert.mk 92 91 44 (r.R k)
  CL := fun k => Cert.mk 92 91 44 (r.CL k)
  CR := fun k => Cert.mk 92 91 44 (r.CR k)
  hl := rfl
  l3 := le_rfl
  wid := rfl
  hp := by norm_num
  hk := by have := G.K9; omega
  b0 := fun x hx => by
    show (iM 320 81 r.Uc 12 x : ℝ)/2^(16*(4+1)) = _
    rw [G.u0 x hx]; split_ifs <;> norm_num
  b1 := fun x hx => by
    show (iM 320 81 r.Uc 13 x : ℝ)/2^(16*(4+1)) = _
    rw [G.u1 x hx]; split_ifs <;> norm_num
  hR := fun i hi q hq o ho => by
    show (iM 256 17 r.Rc i (2*o+q) : ℝ)/2^16 = _
    rcases hi with rfl | rfl
    · rw [G.z0 q hq o ho]; split_ifs <;> norm_num
    · rw [G.z1 q hq o ho]; split_ifs <;> norm_num
  tch := fun x hx y hy => touch_le G.ten G.fp (ij := ij) (by norm_num) (by norm_num) (by rw [g2]; exact D1) g1 (by norm_num)
    (fun a ha j hj => by
      have : ∀ a < 2, ∀ j ≤ 12, 12 ≤ ij a j ∧ ij a j < 21 := by decide
      exact this a ha j hj) G.pN G.cN hx hy
  bot := by
    refine G.bot.pos (den := 2^204*(r.D:ℝ)^2) (by positivity) fun x hx y hy => ?_
    have hy' : y < 2*2^(4+1) := hy
    rw [RawN.bot, semT_append]
    simp only [semT, Int.cast_add, Int.cast_zero]
    have b := bds_Icc (w := 320) (m := r.mm) (x := x) (y := y) (i := 3) (j := 3) (gn := r.gn) (gd := r.gd) (g := 1+r.ε) g1 (Int.mul r.C (p2 160)) (by norm_num)
    rw [show 3+1-3 = 1 from rfl, Icc_self, sum_singleton] at b
    rw [b, g2, id_sem', lft_sem 72 71 44 r.S hy', rgt_sem 72 71 44 r.S (4+1), PL_sem G.ten G.rows 92 91 44 (r.P 0) hx hy, QR_sem G.ten G.rows 92 91 44 (r.R 0) hx hy]
    simp only [V, cm, cn, p2_eq, sq_eq]
    push_cast
    ring
  lev := fun k hk => by
    refine (G.lev k hk).pos (den := (2^32*(r.D:ℝ))*2^44) (by positivity) fun α hα β hβ => ?_
    rw [RawN.lev, semT_append, Int.cast_add]
    rw [lvlT_sem G.ten G.rows 92 91 44 (nx_eq k) (D := 2^32*(r.D:ℝ)) (u' := 1) (v := 0) (w := 0) (by rw [cm, p2_eq, g2, mul_one]) (by norm_num) (by rw [cm, p2_eq, g2]) (by norm_num)
      (by rw [g2]; ring) hα hβ]
    have e : (semT 256 α β (cond (Nat.beq k 8) [dgT (Int.mul (Int.mul (p2 32) r.gd) r.dν), th (Int.neg (p2 76)) (4*21) 14 13 r.N] []) : ℝ) =
        2^32*(r.D:ℝ)*2^44 * if k+1 = 9 then (r.dν:ℝ)/2^44 * dgM 21 12 13 α β - (iM 14 13 r.N α β : ℝ)/((r.gd:ℤ):ℝ) else 0 := by
      by_cases c : k = 8
      · subst c
        rw [show Nat.beq 8 8 = true from rfl, Bool.cond_true, ite_eq_left rfl]
        simp only [semT, Int.cast_add, Int.cast_zero]
        have i := id_sem (w := 256) 14 13 0 r.N hα hβ (Int.neg (p2 76))
        rw [dgT_sem hα, i, Cert.mk]
        simp only [cm, cn, p2_eq, g2]
        field_simp
        ring
      · have : Nat.beq k 8 = false := by
          cases q : Nat.beq k 8
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true q) c
        rw [this, Bool.cond_false, ite_eq_right (by omega)]; simp [semT]
    rw [e, mul_add]
  levL := fun k hk => by
    refine (G.lcl k hk).pos (den := (2^16*2^16)*2^44) (by positivity) fun α hα β hβ => ?_
    rw [tCL, lvLT_sem G.ten 92 91 44 (nx_eq k) (by rw [p2_eq]; norm_num) hα hβ]
  levR := fun k hk => by
    refine (G.lcr k hk).pos (den := (2^16*2^16)*2^44) (by positivity) fun α hα β hβ => ?_
    rw [tCR, lvRT_sem G.ten 92 91 44 (by norm_num) (nx_eq k) (by rw [p2_eq]; norm_num) hα hβ]
  sl := fun i hi j hj => by
    simp only [Layout.normalized, Cert.mk, G.ends.sa i hi j hj]
  sr := fun i hi j hj => by
    simp only [Layout.normalized, Cert.mk, G.ends.sb i hi j hj, Int.cast_neg, neg_div]
  left := by
    refine G.left.pos (den := 2^204*(r.D:ℝ)^2) (by positivity) fun x hx y hy => ?_
    rw [RawN.left, semT_append]
    simp only [semT, Int.cast_add, Int.cast_zero]
    have b := bds_Icc (w := 320) (m := r.mm) (x := x) (y := y) (i := 1) (j := 2) (gn := r.gn) (gd := r.gd) (g := 1+r.ε) g1 (Int.mul r.C (p2 160)) (by norm_num)
    rw [show 2+1-1 = 2 from rfl] at b
    rw [b, g2, id_sem', id_sem 72 71 44 r.S hx hy, rgt_sem 52 51 44 r.SL 4, CF_sem G.ten 92 91 44 (r.CL 0)]
    simp only [V, cm, cn, p2_eq, sq_eq]
    push_cast
    ring
  right := by
    refine G.right.pos (den := 2^204*(r.D:ℝ)^2) (by positivity) fun x hx y hy => ?_
    rw [RawN.right, semT_append]
    simp only [semT, Int.cast_add, Int.cast_zero]
    have b := bds_Icc (w := 320) (m := r.mm) (x := x) (y := y) (i := 3) (j := 3) (gn := r.gn) (gd := r.gd) (g := 1+r.ε) g1 (Int.mul r.C (p2 160)) (by norm_num)
    rw [show 3+1-3 = 1 from rfl] at b
    rw [b, g2, id_sem 72 71 44 r.S hx hy, l_id (B := 44) 1 (2^4) (Int.neg r.V) hx hy, CF_sem G.ten 92 91 44 (r.CR 0)]
    simp only [V, cm, cn, p2_eq, sq_eq]
    push_cast
    ring
  softL := by
    have c0 : (0:ℝ) < r.C := by exact_mod_cast G.C0
    refine Layout.restore (fun x y => (r.C/2^44 : ℝ) *
      rgt 6 (Field.linL (Layout.normalized r.C r.La)) x y) _ ?_
    refine G.sl.pos (den := r.C*2^44*(r.D:ℝ)^2) (by positivity) fun x hx y hy => ?_
    rw [RawN.fieldL, semT_append]
    simp only [semT, Int.cast_add, Int.cast_zero]
    have b := bds_Icc (w := 192) (m := r.mm) (x := x) (y := y) (i := 1) (j := 2) (gn := r.gn) (gd := r.gd) (g := 1+r.ε) g1 (Int.mul r.C r.C) (by norm_num)
    rw [show 2+1-1 = 2 from rfl] at b
    rw [b, g2, id_sem', id_sem 53 52 44 d.Fa hx hy, id_sem 104 103 88 r.Ya hx hy,
      l_id (B := 44) 2 (2^4) _ hx hy, G.ends.left G.C0 hx hy, G.ends.left_sq G.C0 hx hy]
    simp only [cm, cn, sq_eq]
    push_cast
    ring
  softR := by
    have c0 : (0:ℝ) < r.C := by exact_mod_cast G.C0
    refine G.sr.pos (den := r.C*2^44*(r.D:ℝ)^2) (by positivity) fun x hx y hy => ?_
    rw [RawN.fieldR, semT_append]
    simp only [semT, Int.cast_add, Int.cast_zero]
    have b := bds_Icc (w := 192) (m := r.mm) (x := x) (y := y) (i := 3) (j := 6) (gn := r.gn) (gd := r.gd) (g := 1+r.ε) g1 (Int.mul r.C r.C) (by norm_num)
    rw [show 6+1-3 = 4 from rfl] at b
    rw [b, g2, id_sem', l_id (B := 44) 2 (2^6) _ hx hy, l_id (B := 88) 2 (2^6) _ hx hy,
      rgt_sem 52 51 44 r.SR 4]
    have i : x/2^2 < 2^6 := by omega
    have j : y/2^2 < 2^6 := by omega
    simp only [lfts, show 3-1 = 2 from rfl, G.ends.right G.C0 i j, G.ends.right_sq G.C0 i j,
      cm, cn, cs, sq_eq]
    push_cast
    split_ifs <;> ring }

theorem fieldStrong (G : r.FieldGood d) (B : r.Includes) :
    ∀ x < 2^(12+3), ∀ y < 2^(12+3),
      touch (1+r.ε) 12 x y + surcharge r.ε 12 x y ≤ (fieldSmall G).cert.T x y := by
  intro x hx y hy
  have base := (fieldSmall G).cert.tch x hx y hy
  by_cases eq : x = y
  · subst y
    have dead : touch (1+r.ε) 12 x x = 0 := by simp [touch]
    rw [dead, zero_add, surcharge, ite_eq_left rfl, full]
    by_cases c : x/4%2^12 = 0
    · rw [ite_eq_left c, mul_one]
      set v := x%4
      set q := x/2/2^13
      have hv : v < 4 := Nat.mod_lt _ (by decide)
      have hq : q < 2 := by unfold q; omega
      have a : x/2%2^13 = v/2 := by unfold v; omega
      have a0 : x%2 = v%2 := by unfold v; omega
      have b0 : x.testBit 0 = v.testBit 0 := by
        exact (Nat.testBit_mod_two_pow x 2 0).symm
      have b1 : x.testBit 1 = v.testBit 1 := by
        exact (Nat.testBit_mod_two_pow x 2 1).symm
      have gd : 0 < (r.D:ℝ) := by exact_mod_cast G.D0
      obtain ⟨hit0, val⟩ := B v hv q hq
      have g := diag_entry G.ten G.fp (k := 8) (gd := r.gd) (by rw [gd_eq]; exact gd)
        G.pN hx (a := 12+v/2) (by omega) (by omega) (by rw [a]; exact hit0)
      refine le_trans ?_ g
      rw [a0, val, gd_eq]
      simp only [credit, Window.sl, sgnb, Nat.reduceSub, Nat.reduceEqDiff, ite_false, b0, b1, ε]
      split_ifs <;> push_cast <;> field_simp <;> linarith
    · rw [ite_eq_right c, mul_zero]
      simpa only [dead] using base
  · simpa [surcharge, eq] using base
end RawN
end Theory.KitaevCut.Cert
