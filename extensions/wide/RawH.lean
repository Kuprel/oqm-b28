import Flat

/-! Integer data for the hard endpoint. The bulk window has h + 2 bits.
The tensor entries have denominator 2^16 and the coefficients 2^44. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Cert
open Finset Block Window

section
variable {d h wt s w su T : ℕ} {Rc Lc Uc RR LL E1 E2 : Code}
  (t : Ten d (h+1) wt s w su T Rc Lc Uc)
  (r : Rows d (h+1) wt s w su Rc Lc Uc RR LL E1 E2)

def bulkT (d h su uS sS uP sP m : ℕ) (gn gd c1 cδ cS cP : ℤ) (E1 E2 S P R : Code) : List Tm :=
  bdD c1 gn gd m h :: bdF c1 gn gd m h :: idT cδ :: tl cS (2^(h+1)) uS sS S ::
    th (Int.neg cS) (2^(h+1)) uS sS S :: [.cj cP (2*d) uP sP P su E1, .cj cP (2*d) uP sP R su E2]

include r in
theorem bulkT_sem {uS sS uP sP m B : ℕ} {gn gd c1 cδ cS cP : ℤ} {S P R : Code} {g D δ : ℝ}
    (hg : (gn:ℝ) = g*gd) (h1 : (c1:ℝ)*gd^2 = D) (hδ : (cδ:ℝ) = D*δ)
    (hS : (cS:ℝ)*2^B = D) (hP : (cP:ℝ)*(2^B*(2^(T*(h+1))*2^(T*(h+1)))) = -D)
    {x y : ℕ} (hx : x < 2^(h+2)) (hy : y < 2^(h+2)) :
    (semT w x y (bulkT d h su uS sS uP sP m gn gd c1 cδ cS cP E1 E2 S P R) : ℝ) =
      D * (bond g h x y + δ * one x y + lft (mk uS sS B S) x y - rgt (h+1) (mk uS sS B S) x y -
      (fam t).PL (mk uP sP B P) 0 x y - (fam t).QR (mk uP sP B R) 0 x y) := by
  have hy' : y < 2*2^(h+1) := by rw [← pow_succ']; exact hy
  simp only [bulkT, semT]
  push_cast
  rw [← add_assoc, bd_sem hg, id_sem', lft_sem uS sS B S hy', rgt_sem uS sS B S,
    PL_sem t r uP sP B P hx hy, QR_sem t r uP sP B R hx hy, h1, hδ, hS, hP, cn, neg_mul, hS]
  ring
end

structure RawH where
  (K q u d h z b : ℕ)
  (Rc Lc Uc RR LL E1 E2 S : Code)
  (P R CL X : ℕ → Code)
  (c' d0 : ℤ)

namespace RawH
variable (r : RawH)
/-- The coupling: `gd = 4q`, `gn = 4q+u`. -/
def gd : ℕ := Nat.mul 4 r.q
def gn : ℕ := Nat.add (Nat.mul 4 r.q) r.u
def qq : ℤ := Int.ofNat (Nat.mul r.q r.q)
/-- `2^k c q²`. -/
def cq (k c : ℕ) : ℤ := Int.mul (p2 k) (Int.mul (Int.ofNat c) r.qq)
def nx (k : ℕ) : Bool := Nat.ble (k+2) r.K
def tFlat (k : ℕ) : List Tm := lvlT r.d 17 (r.b+1) r.b (p2 34) 0 (p2 34) 0 4 r.z r.RR r.LL (r.P k) (r.P k) (r.R k) (r.P (k+1)) (r.R (k+1)) (r.nx k)

def bFlat : List Tm := bulkT r.d r.h (16*(r.h+1)+1) 60 59 (r.b+1) r.b (Nat.add r.gn r.gd) r.gn r.gd
  (Int.mul (p2 (32*(r.h+1)+40)) 75) (Int.mul (r.cq (32*(r.h+1)) 75) r.d0) (r.cq (32*(r.h+1)) 75) (Int.neg (r.cq 0 75))
  r.E1 r.E2 r.S (r.P 0) (r.R 0)
def cLeft : List Tm := leT r.d r.h (16*(r.h+1)+1) 60 59 (r.b+1) r.b (Nat.add r.gn r.gd) r.gn r.gd (Int.mul (p2 (32*(r.h+1)+40)) 75)
  (Int.mul (p2 (32*(r.h+1)+40)) (Int.mul 75 (Int.ofNat (Nat.add (Nat.mul 16 (Nat.mul r.q r.q)) (Nat.mul r.u r.u))))) (Int.neg (Int.mul (p2 (32*(r.h+1)+40)) (Int.mul 600 (Int.ofNat (Nat.mul r.q r.u)))))
  (r.cq (32*(r.h+1)) 75) (Int.neg (r.cq 0 75)) r.Uc r.S (r.CL 0)
def cHard : List Tm := riT r.d r.h (16*(r.h+1)+1) 60 59 (r.b+1) r.b (Nat.add r.gn r.gd) r.gn r.gd (Int.mul (p2 (32*(r.h+1)+40)) 75) (Int.mul (r.cq (32*(r.h+1)) 75) r.c') (Int.neg (r.cq (32*(r.h+1)) 75)) (Int.neg (r.cq 0 75)) r.Uc r.S (r.X 0)
def tCL (k : ℕ) : List Tm := lvLT r.d 17 (r.b+1) r.b (p2 32) r.Rc (r.CL k) (r.R k) (r.CL (k+1)) (r.nx k)
def tX (k : ℕ) : List Tm := lvRT r.d 17 (r.b+1) r.b (p2 32) r.Lc (r.X k) (r.P k) (r.X (k+1)) (r.nx k)
def tSh (k : ℕ) : List Tm := [th 1 r.d (r.b+1) r.b (r.CL k), th 1 r.d (r.b+1) r.b (r.X k)]

/-- The coupling as a real number. -/
noncomputable def ε : ℝ := r.u/(4*r.q)


structure Good : Prop where
  h0 : 1 ≤ r.h
  zd : r.z < r.d
  q0 : 0 < r.q
  k0 : 0 < r.K
  ten : Ten r.d (r.h+1) 256 17 384 (16*(r.h+1)+1) 16 r.Rc r.Lc r.Uc
  rows : Rows r.d (r.h+1) 256 17 384 (16*(r.h+1)+1) r.Rc r.Lc r.Uc r.RR r.LL r.E1 r.E2
  u0 : ∀ x < 2^(r.h+1), iM 384 (16*(r.h+1)+1) r.Uc r.z x = if x = 0 then 2^(16*(r.h+1)) else 0
  z0 : ∀ q < 2, ∀ o < r.d, iM 256 17 r.Rc r.z (2*o+q) = if q = 0 ∧ o = r.z then 2^16 else 0
  bflat : Ok 384 (2^(r.h+2)) r.bFlat
  flat : ∀ k < r.K, Ok 256 (4*r.d) (r.tFlat k)
  left : Ok 384 (2^(r.h+1)) r.cLeft
  hard : Ok 384 (2^(r.h+1)) r.cHard
  lcl : ∀ k < r.K, Ok 256 (2*r.d) (r.tCL k)
  lx : ∀ k < r.K, Ok 256 (2*r.d) (r.tX k)
  sh : ∀ k < r.K, Ok 256 r.d (r.tSh k)

variable {r}
theorem nx_eq (k : ℕ) : r.nx k = decide (k+1 < r.K) := by
  rw [nx]
  by_cases h : k+1 < r.K
  · rw [decide_eq_true h]; rw [Nat.ble_eq]; omega
  · rw [decide_eq_false h]
    cases q : Nat.ble (k+2) r.K
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true q) (by omega)

theorem cq_eq (k c : ℕ) : (r.cq k c : ℝ) = 2^k*(c*(r.q:ℝ)^2) := by
  show ((Int.mul (p2 k) (Int.mul (Int.ofNat c) r.qq) : ℤ):ℝ) = _
  rw [cm, cm, p2_eq, show ((r.qq : ℤ):ℝ) = (r.q:ℝ)^2 by show (((r.q*r.q : ℕ):ℤ):ℝ) = _; push_cast; ring]
  rfl
theorem gd_eq : ((r.gd : ℤ):ℝ) = 4*r.q := by show (((4*r.q : ℕ):ℤ):ℝ) = _; push_cast; rfl
theorem gn_eq (h : 0 < r.q) : ((r.gn : ℤ):ℝ) = (1+r.ε)*((r.gd : ℤ):ℝ) := by
  have : (r.q:ℝ) ≠ 0 := by positivity
  rw [gd_eq, ε]
  show (((4*r.q+r.u : ℕ):ℤ):ℝ) = _
  push_cast; field_simp


noncomputable def packed (G : r.Good) :
    Packed (fam G.ten) r.K r.ε (r.d0/2^44) (r.c'/2^44) := by
  have q1 : (0:ℝ) < r.q := by exact_mod_cast G.q0
  have g1 := gn_eq G.q0
  have g2 := gd_eq (r := r)
  have D0 : (0:ℝ) < 2^(32*(r.h+1)+44)*(75*(r.q:ℝ)^2) := by positivity
  exact {
  z := r.z
  hz := G.zd
  S := Cert.mk 60 59 44 r.S
  P := fun k => Cert.mk (r.b+1) r.b 44 (r.P k)
  R := fun k => Cert.mk (r.b+1) r.b 44 (r.R k)
  CL := fun k => Cert.mk (r.b+1) r.b 44 (r.CL k)
  X := fun k => Cert.mk (r.b+1) r.b 44 (r.X k)
  hK := G.k0
  b0 := fun x hx => by
    show (iM 384 (16*(r.h+1)+1) r.Uc r.z x : ℝ)/2^(16*(r.h+1)) = _
    rw [G.u0 x hx]; split_ifs <;> push_cast <;> simp
  hR := fun q hq o ho => by
    show (iM 256 17 r.Rc r.z (2*o+q) : ℝ)/2^16 = _
    rw [G.z0 q hq o ho]; split_ifs <;> norm_num
  flatB := by
    refine G.bflat.pos D0 fun x hx y hy => ?_
    rw [bFlat, bulkT_sem G.ten G.rows (B := 44) (g := 1+r.ε) (D := 2^(32*(r.h+1)+44)*(75*(r.q:ℝ)^2))
      (δ := r.d0/2^44) g1 (by rw [g2, cm, p2_eq]; push_cast; ring) (by rw [cm, cq_eq]; push_cast; ring)
      (by rw [cq_eq]; push_cast; ring) (by rw [cn, cq_eq]; push_cast; ring) hx hy]
  flatL := fun k hk => by
    refine (G.flat k hk).pos (den := 2^34*2^44) (by positivity) fun α hα β hβ => ?_
    rw [tFlat, lvlT_sem G.ten G.rows (r.b+1) r.b 44 (nx_eq k) (D := 2^34) (u' := 1) (v := 0) (w := 0) (by rw [p2_eq]; norm_num) (by norm_num) (p2_eq _) (by norm_num)
      (by norm_num) hα hβ]
  left := by
    refine G.left.pos D0 fun x hx y hy => ?_
    have eu : (r.u:ℝ) = 4*r.q*r.ε := by rw [ε]; field_simp
    rw [cLeft, leT_sem G.ten (B := 44) (e := r.ε) (D := 2^(32*(r.h+1)+44)*(75*(r.q:ℝ)^2)) G.h0 g1 (by rw [g2, cm, p2_eq]; push_cast; ring)
      (by rw [cm, cm, p2_eq]; show _*(_*(((16*(r.q*r.q)+r.u*r.u : ℕ):ℤ):ℝ)) = _; push_cast; rw [eu]; ring)
      (by rw [cn, cm, cm, p2_eq]; show -(_*(_*(((r.q*r.u : ℕ):ℤ):ℝ))) = _; push_cast; rw [eu]; ring)
      (by rw [cq_eq]; push_cast; ring) (by rw [cn, cq_eq]; push_cast; ring) hx hy]
  levL := fun k hk => by
    refine (G.lcl k hk).pos (den := (2^16*2^16)*2^44) (by positivity) fun α hα β hβ => ?_
    rw [tCL, lvLT_sem G.ten (r.b+1) r.b 44 (nx_eq k) (by rw [p2_eq]; norm_num) hα hβ]
  hard := by
    refine G.hard.pos D0 fun x hx y hy => ?_
    rw [cHard, riT_sem G.ten (B := 44) (g := 1+r.ε) (D := 2^(32*(r.h+1)+44)*(75*(r.q:ℝ)^2)) (β := 1) (δ := r.c'/2^44) g1 (by rw [g2, cm, p2_eq]; push_cast; ring) (by rw [cm, cq_eq]; push_cast; ring)
      (by rw [cn, cq_eq]; push_cast; ring) (by rw [cn, cq_eq]; push_cast; ring) hx hy]
    ring
  levX := fun k hk => by
    refine (G.lx k hk).pos (den := (2^16*2^16)*2^44) (by positivity) fun α hα β hβ => ?_
    rw [tX, lvRT_sem G.ten (r.b+1) r.b 44 (Nat.zero_lt_of_lt G.zd) (nx_eq k) (by rw [p2_eq]; norm_num) hα hβ]
  short := fun k hk => by
    refine (G.sh k hk).pos (den := 2^44) (by positivity) fun α hα β hβ => ?_
    simp only [tSh, semT]
    push_cast
    rw [id_sem (r.b+1) r.b 44 (r.CL k) hα hβ, id_sem (r.b+1) r.b 44 (r.X k) hα hβ]
    push_cast; ring }
end RawH

end Theory.KitaevCut.Cert
