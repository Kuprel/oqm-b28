import SweepMix
import SweepLift
import BalanceNode
import GateMix
import BandExtra

/-! Interpolate the energy estimate and the ordinary noise estimate.
The two penalties from the width of the ramp use thirteen copies of ε².
The corrected noise estimate is a separate hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Count.Balance
open Window Cert Finset
open Lift (NumW NumN EndNode NodeN quadOK weight)
noncomputable section

variable {e : ℝ}

section
variable (n : NumW)
def wgap1 : ℚ := first - (n.w + 934*n.d)
def wgap4 : ℚ := -n.q - 1000*n.d - 1/12000
def wgap5 : ℚ := n.w - n.q - n.E - 5*n.d
end

def matchesW (a : NumW) (p : Profile) : Prop :=
  p.E = a.E ∧ p.d = a.d ∧ p.w = a.w + 65*a.d - 13*a.e^2 ∧
  0 ≤ a.E ∧ 0 ≤ a.d ∧ 0 ≤ wgap5 a
instance (a : NumW) (p : Profile) : Decidable (matchesW a p) := by unfold matchesW; infer_instance

def PairW (a b : NumW) : Prop :=
  a.e = 101/1000 ∧ b.e = 1/10 ∧ matchesW a P ∧ matchesW b Q₀ ∧
  sliceOK (wgap1 a) (wgap1 b) (1739*mulW) ∧ quadOK (wgap4 a) (wgap4 b) (1007*mulW)
instance (a b : NumW) : Decidable (PairW a b) := by unfold PairW; infer_instance

theorem betweenW {a b : NumW} (A : EndNode a) (B : EndNode b) (h : PairW a b)
    {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (start : (1:ℝ)-fraction ≤ t) (he : 0 < coupling t) :
    HeldW (coupling t) (energyAt t) first (costAt t) (shiftAt t) := by
  obtain ⟨ha,hb,⟨a1,a2,a3,k1,k3,k5⟩,⟨b1,b2,b3,k2,k4,k6⟩,q1,q7⟩ := h
  have z : (1-t)*(a.e:ℝ)+t*b.e = coupling t := by rw [ha,hb,coupling]; push_cast; rfl
  rw [← z] at he
  rw [← z]
  obtain ⟨CA, ⟨XA⟩⟩ := A
  obtain ⟨CB, ⟨XB⟩⟩ := B
  have u0 : 0 ≤ 1-t := by linarith
  have s : 0 ≤ t*(1-t) := mul_nonneg t0 u0
  have q1 := q1.real start t1
  have q7 := q7.real t0 t1
  have k1 : (0:ℝ) ≤ a.E := by exact_mod_cast k1
  have k2 : (0:ℝ) ≤ b.E := by exact_mod_cast k2
  have k3 : (0:ℝ) ≤ a.d := by exact_mod_cast k3
  have k4 : (0:ℝ) ≤ b.d := by exact_mod_cast k4
  have k5 : (0:ℝ) ≤ (wgap5 a) := by exact_mod_cast k5
  have k6 : (0:ℝ) ≤ (wgap5 b) := by exact_mod_cast k6
  have g0 : (0:ℝ) ≤ t*(1-t)*((b.e:ℝ)-a.e)^2 := mul_nonneg s (sq_nonneg _)
  have k7 := add_nonneg (mul_nonneg u0 k5) (mul_nonneg t0 k6)
  simp only [wgap1, wgap4, wgap5, Lift.NumW.w, mulW] at q1 q7 k7
  push_cast at q1 q7 k7
  refine HeldW.of (CA.mix CB (by norm_num) (by norm_num) (by norm_num) t0 t1 (D := t*(1-t)*((b.e:ℝ)-a.e)^2*(801/800)) (by norm_num))
    (XA.mix XB (by norm_num) (by norm_num) (by norm_num) t0 t1 (by norm_num)) (by norm_num) le_rfl he (add_nonneg (mul_nonneg u0 k1) (mul_nonneg t0 k2))
    (add_nonneg (add_nonneg (mul_nonneg u0 k3) (mul_nonneg t0 k4)) (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [ww, energyAt, costAt, shiftAt, blend, a1, a2, a3, b1, b2, b3, Lift.NumW.w, mulC, mulW, ha, hb]
    push_cast
    linarith only [q1,q7,k7,s]

section
variable (z : NumN)
def ggap1 : ℚ := gnuq - z.n
def ggap2 : ℚ := gnuq + gdnu - (z.n + z.m)
def ggap3 : ℚ := gcQ - (z.c0 + z.c1 + z.c2 + 9*z.n)
end

def PairG (a b : NumN) : Prop :=
  (b.e < a.e ∧ 0 ≤ a.n ∧ 0 ≤ b.n ∧ 0 ≤ a.m ∧ 0 ≤ b.m ∧ 0 ≤ a.c0+a.c1+a.c2 ∧ 0 ≤ b.c0+b.c1+b.c2) ∧
  quadOK (ggap1 a) (ggap1 b) (gCQ*(b.e-a.e)^2) ∧ quadOK (ggap2 a) (ggap2 b) (gCQ*(b.e-a.e)^2) ∧ quadOK (ggap3 a) (ggap3 b) (18*gCQ*(b.e-a.e)^2)
instance (a b : NumN) : Decidable (PairG a b) := by unfold PairG; infer_instance

theorem betweenG {a b : NumN} (A : NodeG a) (B : NodeG b) (h : PairG a b) {e : ℝ} (he : 0 < e) (h1 : (b.e:ℝ) ≤ e) (h2 : e ≤ a.e) (ha : 0 < gateScale a.e) (hb : 0 < gateScale b.e) (hm : 0 < gateScale e) : HeldGate e he := by
  obtain ⟨⟨k0, k1, k2, k3, k4, k5, k6⟩, q1, q2, q3⟩ := h
  obtain ⟨t, t0, t1, rfl⟩ := weight (by exact_mod_cast k0 : (b.e:ℝ) < a.e) h1 h2
  obtain ⟨A⟩ := A
  obtain ⟨B⟩ := B
  have u0 : 0 ≤ 1-t := by linarith
  have s : 0 ≤ t*(1-t) := mul_nonneg t0 u0
  have q1 := q1.real t0 t1
  have q2 := q2.real t0 t1
  have q3 := q3.real t0 t1
  have k1 : (0:ℝ) ≤ a.n := by exact_mod_cast k1
  have k2 : (0:ℝ) ≤ b.n := by exact_mod_cast k2
  have k3 : (0:ℝ) ≤ a.m := by exact_mod_cast k3
  have k4 : (0:ℝ) ≤ b.m := by exact_mod_cast k4
  have k5 : (0:ℝ) ≤ a.c0+a.c1+a.c2 := by exact_mod_cast k5
  have k6 : (0:ℝ) ≤ b.c0+b.c1+b.c2 := by exact_mod_cast k6
  have g0 : (0:ℝ) ≤ gCQ*(t*(1-t)*((b.e:ℝ)-a.e)^2) := mul_nonneg gCQ0 (mul_nonneg s (sq_nonneg _))
  have k7 := add_nonneg (mul_nonneg u0 k5) (mul_nonneg t0 k6)
  simp only [ggap1, ggap2, ggap3] at q1 q2 q3
  push_cast at q1 q2 q3
  have A' : GateCert 3 1 4 67 9 12 2 (a.e:ℝ) gCQ a.n a.m ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 0) ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 1) ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 2) := A
  have B' : GateCert 3 1 4 67 9 12 2 (b.e:ℝ) gCQ b.n b.m ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 0) ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 1) ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 2) := B
  refine HeldGate.of (GateCert.mix (D := gCQ*(t*(1-t)*((b.e:ℝ)-a.e)^2)) A' B' ha hb t0 t1 gCQ0 le_rfl) (by norm_num) he hm
    (add_nonneg (add_nonneg (mul_nonneg u0 k1) (mul_nonneg t0 k2)) g0) (add_nonneg (mul_nonneg u0 k3) (mul_nonneg t0 k4)) ?_ ?_ ?_ ?_
  all_goals (try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]); push_cast; linarith

def matchesN (a : NumN) (p : Profile) : Prop :=
  p.ν = a.n ∧ p.δ = a.m ∧ p.c = a.c0+a.c1+a.c2+9*a.n ∧
  0 ≤ a.n ∧ 0 ≤ a.m ∧ 0 ≤ a.c0+a.c1+a.c2
instance (a : NumN) (p : Profile) : Decidable (matchesN a p) := by unfold matchesN; infer_instance

def PairN (a b : NumN) : Prop :=
  a.e = 101/1000 ∧ b.e = 1/10 ∧ matchesN a P ∧ matchesN b Q₀
instance (a b : NumN) : Decidable (PairN a b) := by unfold PairN; infer_instance

theorem betweenN {a b : NumN} (A : NodeN a) (B : NodeN b) (h : PairN a b)
    {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (he : 0 < coupling t) (extra : Extra (coupling t) he t)
    (hg : HeldGate (coupling t) he) : HeldN (coupling t) he t := by
  obtain ⟨ha,hb,⟨a1,a2,a3,k1,k3,k5⟩,⟨b1,b2,b3,k2,k4,k6⟩⟩ := h
  have z : (1-t)*(a.e:ℝ)+t*b.e = coupling t := by rw [ha,hb,coupling]; push_cast; rfl
  revert he extra hg
  rw [← z]
  intro he extra hg
  obtain ⟨A⟩ := A
  obtain ⟨B⟩ := B
  have u0 : 0 ≤ 1-t := by linarith
  have s : 0 ≤ t*(1-t) := mul_nonneg t0 u0
  have k1 : (0:ℝ) ≤ a.n := by exact_mod_cast k1
  have k2 : (0:ℝ) ≤ b.n := by exact_mod_cast k2
  have k3 : (0:ℝ) ≤ a.m := by exact_mod_cast k3
  have k4 : (0:ℝ) ≤ b.m := by exact_mod_cast k4
  have k5 : (0:ℝ) ≤ a.c0+a.c1+a.c2 := by exact_mod_cast k5
  have k6 : (0:ℝ) ≤ b.c0+b.c1+b.c2 := by exact_mod_cast k6
  have g0 : (0:ℝ) ≤ CQ*(t*(1-t)*((b.e:ℝ)-a.e)^2) := mul_nonneg CQ0 (mul_nonneg s (sq_nonneg _))
  have k7 := add_nonneg (mul_nonneg u0 k5) (mul_nonneg t0 k6)
  have A' : NoiseCert 3 1 4 79 9 12 2 (a.e:ℝ) CQ a.n a.m ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 0) ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 1) ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 2) := A
  have B' : NoiseCert 3 1 4 79 9 12 2 (b.e:ℝ) CQ b.n b.m ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 0) ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 1) ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 2) := B
  refine HeldN.of (NoiseCert.mix (D := CQ*(t*(1-t)*((b.e:ℝ)-a.e)^2)) A' B' t0 t1 CQ0 le_rfl) le_rfl he
    (add_nonneg (add_nonneg (mul_nonneg u0 k1) (mul_nonneg t0 k2)) g0) (add_nonneg (mul_nonneg u0 k3) (mul_nonneg t0 k4)) ?_ ?_ ?_ ?_ extra hg
  rw [ha,hb] at g0
  push_cast at g0
  all_goals
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, nuq, dnu, cQ,
      blend, mulN, a1,a2,a3,b1,b2,b3,ha,hb]
    push_cast
    linarith only [k7,g0]

end
end Theory.KitaevCut.Count.Balance
