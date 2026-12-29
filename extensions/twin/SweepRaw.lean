import SweepBottom
import SweepSmall

/-! The ramp certificate with an arbitrary word dimension and precision. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Cert
open Finset Block Window

structure RawSweep where
  (K q u d z b : ℕ)
  (Rc Lc Uc RR LL E1 E2 : Code)
  (S Λ F Y : ℕ → Code)
  (P R : ℕ → ℕ → Code)
  (CL CR X : ℕ → Code)
  (E c c' d0 : ℤ)
  dr : ℕ → ℤ

namespace RawSweep
open RawW
variable (r : RawSweep)
/-- The coupling: `gd = 4q`, `gn = 4q+u`. -/
def gd : ℕ := Nat.mul 4 r.q
def gn : ℕ := Nat.add (Nat.mul 4 r.q) r.u
def qq : ℤ := Int.ofNat (Nat.mul r.q r.q)
/-- `2^k c q²`. -/
def cq (k c : ℕ) : ℤ := Int.mul (p2 k) (Int.mul (Int.ofNat c) r.qq)
def nx (k : ℕ) : Bool := Nat.ble (k+2) r.K
def tFlat (k : ℕ) : List Tm := lvlT r.d 17 (r.b+1) r.b (p2 34) 0 (p2 34) 0 4 r.z r.RR r.LL (r.P 0 k) (r.P 0 k) (r.R 0 k) (r.P 0 (k+1)) (r.R 0 (k+1)) (r.nx k)
def tSeg (s σ k : ℕ) : List Tm := lvlT r.d 17 (r.b+1) r.b (Int.mul (p2 34) (Int.add (Int.mul 200 (l3 s)) (τ σ))) (Int.neg (Int.mul (p2 34) (τ σ)))
  (Int.mul (p2 34) (Int.mul 200 (l3 s))) (cond (Nat.beq k 4) (Int.mul (p2 32) (Int.mul (l3 s) r.E)) 0) (Int.mul 800 (l3 s)) r.z
  r.RR r.LL (r.P (s+σ) k) (r.P (s+1-σ) k) (r.R (s+σ) k) (r.P (s+σ) (k+1)) (r.R (s+σ) (k+1)) (r.nx k)
def bFlat : List Tm := sweepT r.d 5 97 72 71 53 52 105 104 (r.b+1) r.b (Nat.add r.gn r.gd) r.gn r.gd (Int.mul (p2 227) 2400) 0 0 (Int.mul (r.cq 192 75) r.d0)
  (r.cq 192 75) (Int.neg (r.cq 192 75)) 0 (Int.neg (r.cq 0 75)) r.E1 r.E2 (r.S 0) (r.S 0) (r.Λ 0) (r.F 0) (r.Y 0) (r.P 0 0) (r.R 0 0)
def bSeg (s σ : ℕ) : List Tm := sweepT r.d 5 97 72 71 53 52 105 104 (r.b+1) r.b (Nat.add r.gn r.gd) r.gn r.gd (Int.mul (p2 227) (Int.mul 3 (b8 (s+σ)))) (r.cq 188 3)
  (Int.neg (r.cq 143 3))
  (Int.sub (Int.mul (r.cq 192 75) (cond (Nat.beq σ 0) r.d0 (r.dr s))) (Int.mul (r.cq 187 3) (Int.add (p2 44) r.E)))
  (r.cq 192 75) (Int.neg (Int.add (r.cq 192 75) (Int.mul (r.cq 189 1) (Int.mul (τ σ) (i3 s)))))
  (Int.mul (r.cq 189 1) (Int.mul (τ σ) (i3 s))) (Int.neg (r.cq 0 75)) r.E1 r.E2 (r.S (s+σ)) (r.S (s+1-σ)) (r.Λ (s+σ)) (r.F (s+σ)) (r.Y (s+σ)) (r.P (s+σ) 0) (r.R (s+σ) 0)
def cLeft : List Tm := leT r.d 5 97 72 71 (r.b+1) r.b (Nat.add r.gn r.gd) r.gn r.gd (Int.mul (p2 232) 75)
  (Int.mul (p2 232) (Int.mul 75 (Int.ofNat (Nat.add (Nat.mul 16 (Nat.mul r.q r.q)) (Nat.mul r.u r.u))))) (Int.neg (Int.mul (p2 232) (Int.mul 600 (Int.ofNat (Nat.mul r.q r.u)))))
  (r.cq 192 75) (Int.neg (r.cq 0 75)) r.Uc (r.S 0) (r.CL 0)
def cRight : List Tm := riT r.d 5 97 72 71 (r.b+1) r.b (Nat.add r.gn r.gd) r.gn r.gd 0 (Int.mul (r.cq 192 75) r.c) (Int.neg (r.cq 192 75)) (Int.neg (r.cq 0 75)) r.Uc (r.S 2) (r.CR 0)
def cHard : List Tm := riT r.d 5 97 72 71 (r.b+1) r.b (Nat.add r.gn r.gd) r.gn r.gd (Int.mul (p2 232) 75) (Int.mul (r.cq 192 75) r.c') (Int.neg (r.cq 192 75)) (Int.neg (r.cq 0 75)) r.Uc (r.S 0) (r.X 0)
def tCL (k : ℕ) : List Tm := lvLT r.d 17 (r.b+1) r.b (p2 32) r.Rc (r.CL k) (r.R 0 k) (r.CL (k+1)) (r.nx k)
def tCR (k : ℕ) : List Tm := lvRT r.d 17 (r.b+1) r.b (p2 32) r.Lc (r.CR k) (r.P 2 k) (r.CR (k+1)) (r.nx k)
def tX (k : ℕ) : List Tm := lvRT r.d 17 (r.b+1) r.b (p2 32) r.Lc (r.X k) (r.P 0 k) (r.X (k+1)) (r.nx k)
def tSh (k : ℕ) : List Tm := [th 1 r.d (r.b+1) r.b (r.CL k), th 1 r.d (r.b+1) r.b (r.X k)]

/-- The coupling as a real number. -/
noncomputable def ε : ℝ := r.u/(4*r.q)

/-- Everything the kernel has to check. Rows are `256` bits per entry on the levels, `320` on words. -/
structure Good : Prop where
  zd : r.z < r.d
  q0 : 0 < r.q
  K5 : 5 ≤ r.K
  ten : Ten r.d (5+1) 256 17 320 97 16 r.Rc r.Lc r.Uc
  rows : Rows r.d (5+1) 256 17 320 97 r.Rc r.Lc r.Uc r.RR r.LL r.E1 r.E2
  sy : ∀ q < 3, ∀ i < 2^6, ∀ j < 2^6, iM 53 52 (r.Λ q) i j = -iM 53 52 (r.Λ q) j i
  yy : ∀ q < 3, ∀ i < 2^6, ∀ j < 2^6, iM 105 104 (r.Y q) i j = ∑ z ∈ range (2^6), iM 53 52 (r.Λ q) z i * iM 53 52 (r.Λ q) z j
  ff : ∀ q < 3, ∀ i < 2^7, ∀ j < 2^7, 2 * iM 53 52 (r.F q) i j = comm 5 53 52 (r.Λ q) i j
  u0 : ∀ x < 2^6, iM 320 97 r.Uc r.z x = if x = 0 then 2^96 else 0
  z0 : ∀ q < 2, ∀ o < r.d, iM 256 17 r.Rc r.z (2*o+q) = if q = 0 ∧ o = r.z then 2^16 else 0
  bflat : Ok 320 (2^7) r.bFlat
  bseg : ∀ s < 2, ∀ σ < 2, Ok 320 (2^7) (r.bSeg s σ)
  flat : ∀ k < r.K, Ok 256 (4*r.d) (r.tFlat k)
  seg : ∀ s < 2, ∀ σ < 2, ∀ k < r.K, Ok 256 (4*r.d) (r.tSeg s σ k)
  left : Ok 320 (2^6) r.cLeft
  right : Ok 320 (2^6) r.cRight
  hard : Ok 320 (2^6) r.cHard
  lcl : ∀ k < r.K, Ok 256 (2*r.d) (r.tCL k)
  lcr : ∀ k < r.K, Ok 256 (2*r.d) (r.tCR k)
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

local macro "sweep_knots" : tactic => `(tactic| simp only [cm, ca, cs, cn, p2_eq, v1, v2, v3, v4, v5, v6, v7, v8, v9, show Nat.beq 0 0 = true from rfl,
  show Nat.beq 1 0 = false from rfl, Bool.cond_true, Bool.cond_false, ite_true, ite_false, one_ne_zero, zero_add, add_zero, Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero])

noncomputable def small (G : r.Good) :
    EndSmall (fam G.ten) r.K 5 600 200 r.ε (r.E/2^44) (r.d0/2^44) (r.c/2^44) (fun s => (r.dr s:ℝ)/2^44) (r.c'/2^44) := by
  have q1 : (0:ℝ) < r.q := by exact_mod_cast G.q0
  have g1 := gn_eq G.q0
  have g2 := gd_eq (r := r)
  have D0 : (0:ℝ) < 2^236*(75*(r.q:ℝ)^2) := by positivity
  exact {
  z := r.z
  hz := G.zd
  S := fun q => Cert.mk 72 71 44 (r.S q)
  Λ := fun q => Field.reward 5 (if q < 3 then Cert.mk 53 52 44 (r.Λ q) else fun _ _ => 0)
  P := fun q k => Cert.mk (r.b+1) r.b 44 (r.P q k)
  R := fun q k => Cert.mk (r.b+1) r.b 44 (r.R q k)
  CL := fun k => Cert.mk (r.b+1) r.b 44 (r.CL k)
  CR := fun k => Cert.mk (r.b+1) r.b 44 (r.CR k)
  X := fun k => Cert.mk (r.b+1) r.b 44 (r.X k)
  hK := by have := G.K5; omega
  b0 := fun x hx => by
    show (iM 320 97 r.Uc r.z x : ℝ)/2^(16*(5+1)) = _
    rw [G.u0 x hx]; split_ifs <;> norm_num
  hR := fun q hq o ho => by
    show (iM 256 17 r.Rc r.z (2*o+q) : ℝ)/2^16 = _
    rw [G.z0 q hq o ho]; split_ifs <;> norm_num
  sΛ := fun q => by
    refine Field.skew_bound ?_
    intro i hi j hj
    split_ifs with h
    · show (_:ℝ)/_ = -(_/_)
      rw [G.sy q h i hi j hj]
      push_cast
      ring
    · norm_num
  flatB := by
    refine G.bflat.pos D0 fun x hx y hy => ?_
    rw [bFlat, sweepT_sem G.ten G.rows (B := 44) (g := 1+r.ε) (D := 2^236*(75*(r.q:ℝ)^2)) (β := 1) (γ := 0) (δ := r.d0/2^44) (μ := 1) (ν := 0) (G.ff 0 (by norm_num)) (G.yy 0 (by norm_num))
      g1 (by rw [g2, cm, p2_eq]; push_cast; ring) (by norm_num) (by norm_num) (by rw [cm, cq_eq]; push_cast; ring) (by rw [cq_eq]; push_cast; ring) (by rw [cn, cq_eq]; push_cast; ring)
      (by norm_num) (by rw [cn, cq_eq]; push_cast; ring) hx hy]
    ring
  segB := fun s hs σ hσ => by
    have q3 : s+σ < 3 := by omega
    refine (G.bseg s hs σ hσ).pos D0 fun x hx y hy => ?_
    rw [bSeg, sweepT_sem G.ten G.rows (B := 44) (g := 1+r.ε) (D := 2^236*(75*(r.q:ℝ)^2)) (β := b8 (s+σ)/800) (γ := 1/800)
      (δ := (if σ = 0 then (r.d0:ℝ)/2^44 else (r.dr s:ℝ)/2^44) - (1+(r.E:ℝ)/2^44)/800) (μ := 1 + τ σ/(200*l3 s)) (ν := -(τ σ/(200*l3 s))) (G.ff _ q3) (G.yy _ q3)
      g1 (by rw [g2, cm, cm, p2_eq]; push_cast; ring) (by rw [cq_eq]; push_cast; ring) (by rw [cn, cq_eq]; push_cast; ring) ?_ (by rw [cq_eq]; push_cast; ring) ?_ ?_
      (by rw [cn, cq_eq]; push_cast; ring) hx hy]
    · simp only [ite_eq_left q3]
      rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> rcases (show σ = 0 ∨ σ = 1 by omega) with rfl | rfl <;> sweep_knots <;> norm_num <;> (left; ring1)
    all_goals (rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> rcases (show σ = 0 ∨ σ = 1 by omega) with rfl | rfl <;> sweep_knots <;> simp only [cq_eq] <;> push_cast <;> ring1)
  flatL := fun k hk => by
    refine (G.flat k hk).pos (den := 2^34*2^44) (by positivity) fun α hα β hβ => ?_
    rw [tFlat, lvlT_sem G.ten G.rows (r.b+1) r.b 44 (nx_eq k) (D := 2^34) (u' := 1) (v := 0) (w := 0) (by rw [p2_eq]; norm_num) (by norm_num) (p2_eq _) (by norm_num)
      (by norm_num) hα hβ]
  segL := fun s hs σ hσ k hk => by
    refine (G.seg s hs σ hσ k hk).pos (den := (2^34*(200*l3 s))*2^44) (by rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> sweep_knots <;> norm_num) fun α hα β hβ => ?_
    rw [tSeg, lvlT_sem G.ten G.rows (r.b+1) r.b 44 (nx_eq k) (D := 2^34*(200*l3 s)) (u' := 1 + (if σ = 0 then 1 else -1)/(if s = 0 then ((600:ℕ):ℝ) else (200:ℕ)))
      (v := -((if σ = 0 then 1 else -1)/(if s = 0 then ((600:ℕ):ℝ) else (200:ℕ)))) (w := if k+1 = 5 then (r.E:ℝ)/2^44/((600:ℕ)+(200:ℕ)) else 0) ?_ ?_ ?_ ?_ ?_ hα hβ]
    · rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> rcases (show σ = 0 ∨ σ = 1 by omega) with rfl | rfl <;> sweep_knots <;> norm_num
    · rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> rcases (show σ = 0 ∨ σ = 1 by omega) with rfl | rfl <;> sweep_knots <;> norm_num
    · rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> sweep_knots <;> norm_num
    · by_cases c : k = 4
      · subst c
        rw [ite_eq_left (by norm_num), show Nat.beq 4 4 = true from rfl, Bool.cond_true]
        rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> sweep_knots <;> norm_num <;> ring
      · have : Nat.beq k 4 = false := by
          cases q : Nat.beq k 4
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true q) c
        rw [ite_eq_right (by omega), this, Bool.cond_false]; simp
    · rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> sweep_knots <;> norm_num
  left := by
    refine G.left.pos D0 fun x hx y hy => ?_
    have eu : (r.u:ℝ) = 4*r.q*r.ε := by rw [ε]; field_simp
    rw [cLeft, leT_sem G.ten (B := 44) (e := r.ε) (D := 2^236*(75*(r.q:ℝ)^2)) (by norm_num) g1 (by rw [g2, cm, p2_eq]; push_cast; ring)
      (by rw [cm, cm, p2_eq]; show _*(_*(((16*(r.q*r.q)+r.u*r.u : ℕ):ℤ):ℝ)) = _; push_cast; rw [eu]; ring)
      (by rw [cn, cm, cm, p2_eq]; show -(_*(_*(((r.q*r.u : ℕ):ℤ):ℝ))) = _; push_cast; rw [eu]; ring)
      (by rw [cq_eq]; push_cast; ring) (by rw [cn, cq_eq]; push_cast; ring) hx hy]
  levL := fun k hk => by
    refine (G.lcl k hk).pos (den := (2^16*2^16)*2^44) (by positivity) fun α hα β hβ => ?_
    rw [tCL, lvLT_sem G.ten (r.b+1) r.b 44 (nx_eq k) (by rw [p2_eq]; norm_num) hα hβ]
  right := by
    refine G.right.pos D0 fun x hx y hy => ?_
    rw [cRight, riT_sem G.ten (B := 44) (g := 1+r.ε) (D := 2^236*(75*(r.q:ℝ)^2)) (β := 0) (δ := r.c/2^44) g1 (by norm_num) (by rw [cm, cq_eq]; push_cast; ring)
      (by rw [cn, cq_eq]; push_cast; ring) (by rw [cn, cq_eq]; push_cast; ring) hx hy]
    ring
  levR := fun k hk => by
    refine (G.lcr k hk).pos (den := (2^16*2^16)*2^44) (by positivity) fun α hα β hβ => ?_
    rw [tCR, lvRT_sem G.ten (r.b+1) r.b 44 (by have := G.zd; omega) (nx_eq k) (by rw [p2_eq]; norm_num) hα hβ]
  hard := by
    refine G.hard.pos D0 fun x hx y hy => ?_
    rw [cHard, riT_sem G.ten (B := 44) (g := 1+r.ε) (D := 2^236*(75*(r.q:ℝ)^2)) (β := 1) (δ := r.c'/2^44) g1 (by rw [g2, cm, p2_eq]; push_cast; ring) (by rw [cm, cq_eq]; push_cast; ring)
      (by rw [cn, cq_eq]; push_cast; ring) (by rw [cn, cq_eq]; push_cast; ring) hx hy]
    ring
  levX := fun k hk => by
    refine (G.lx k hk).pos (den := (2^16*2^16)*2^44) (by positivity) fun α hα β hβ => ?_
    rw [tX, lvRT_sem G.ten (r.b+1) r.b 44 (by have := G.zd; omega) (nx_eq k) (by rw [p2_eq]; norm_num) hα hβ]
  short := fun k hk => by
    refine (G.sh k hk).pos (den := 2^44) (by positivity) fun α hα β hβ => ?_
    simp only [tSh, semT]
    push_cast
    rw [id_sem (r.b+1) r.b 44 (r.CL k) hα hβ, id_sem (r.b+1) r.b 44 (r.X k) hα hβ]
    push_cast; ring }
end RawSweep

end Theory.KitaevCut.Cert
