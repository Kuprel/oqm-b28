import SweepMix
import SweepLift
import Interval98Node
import GateMix
import BandExtra

/-! Interpolate the energy estimate and the ordinary noise estimate.
The two penalties from the width of the ramp use thirteen copies of ε².
The corrected noise estimate is a separate hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Count.Interval98
open Window Cert Finset
open Lift (NumW NumN EndNode NodeN quadOK weight)
noncomputable section

variable {e : ℝ}

section
variable (n : NumW)
def wgap1 : ℚ := w₁ - (n.w + 934*n.d)
def wgap2 : ℚ := w₂ + 68/25*(49/500-n.e) + 799*d₀ - (n.w + 864*n.d - 13*n.e^2)
def wgap3 : ℚ := w₂ + 68/25*(49/500-n.e) - (n.w + 65*n.d - 13*n.e^2)
def wgap4 : ℚ := -n.q - 1000*n.d - 1/7000
def wgap5 : ℚ := n.w - n.q - n.E - 5*n.d
end

/-- Neighbouring certificates are close enough. -/
def PairW (a b : NumW) : Prop :=
  (b.e < a.e ∧ 0 ≤ a.E ∧ 0 ≤ b.E ∧ 0 ≤ a.d ∧ 0 ≤ b.d ∧ 0 ≤ (wgap5 a) ∧ 0 ≤ (wgap5 b)) ∧
  (quadOK (wgap1 a) (wgap1 b) (1739*(801/800)*(b.e-a.e)^2) ∧ quadOK (a.E-E₀+(wgap1 a)) (b.E-E₀+(wgap1 b)) (1739*(801/800)*(b.e-a.e)^2)) ∧
  (quadOK (wgap2 a) (wgap2 b) ((1669*(801/800)+13)*(b.e-a.e)^2) ∧ quadOK (a.E-E₀+(wgap2 a)) (b.E-E₀+(wgap2 b)) ((1669*(801/800)+13)*(b.e-a.e)^2)) ∧
  (quadOK (wgap3 a) (wgap3 b) ((870*(801/800)+13)*(b.e-a.e)^2) ∧ quadOK (a.E-E₀+(wgap3 a)) (b.E-E₀+(wgap3 b)) ((870*(801/800)+13)*(b.e-a.e)^2)) ∧
  quadOK (wgap4 a) (wgap4 b) (1007*(801/800)*(b.e-a.e)^2)
instance (a b : NumW) : Decidable (PairW a b) := by unfold PairW; infer_instance

set_option maxHeartbeats 1600000 in
theorem betweenW {a b : NumW} (A : EndNode a) (B : EndNode b) (h : PairW a b) {e : ℝ} (he : 0 < e) (h1 : (b.e:ℝ) ≤ e) (h2 : e ≤ a.e) :
    HeldW e E₀ w₁ w₂ d₀ := by
  obtain ⟨⟨k0, k1, k2, k3, k4, k5, k6⟩, ⟨q1, q2⟩, ⟨q3, q4⟩, ⟨q5, q6⟩, q7⟩ := h
  obtain ⟨t, t0, t1, rfl⟩ := weight (by exact_mod_cast k0 : (b.e:ℝ) < a.e) h1 h2
  obtain ⟨CA, ⟨XA⟩⟩ := A
  obtain ⟨CB, ⟨XB⟩⟩ := B
  have u0 : 0 ≤ 1-t := by linarith
  have s : 0 ≤ t*(1-t) := mul_nonneg t0 u0
  have q1 := q1.real t0 t1
  have q2 := q2.real t0 t1
  have q3 := q3.real t0 t1
  have q4 := q4.real t0 t1
  have q5 := q5.real t0 t1
  have q6 := q6.real t0 t1
  have q7 := q7.real t0 t1
  have k1 : (0:ℝ) ≤ a.E := by exact_mod_cast k1
  have k2 : (0:ℝ) ≤ b.E := by exact_mod_cast k2
  have k3 : (0:ℝ) ≤ a.d := by exact_mod_cast k3
  have k4 : (0:ℝ) ≤ b.d := by exact_mod_cast k4
  have k5 : (0:ℝ) ≤ (wgap5 a) := by exact_mod_cast k5
  have k6 : (0:ℝ) ≤ (wgap5 b) := by exact_mod_cast k6
  have g0 : (0:ℝ) ≤ t*(1-t)*((b.e:ℝ)-a.e)^2 := mul_nonneg s (sq_nonneg _)
  have k7 := add_nonneg (mul_nonneg u0 k5) (mul_nonneg t0 k6)
  simp only [wgap1, wgap2, wgap3, wgap4, wgap5, Lift.NumW.w] at q1 q2 q3 q4 q5 q6 q7 k7
  push_cast at q1 q2 q3 q4 q5 q6 q7 k7
  refine HeldW.of (CA.mix CB (by norm_num) (by norm_num) (by norm_num) t0 t1 (D := t*(1-t)*((b.e:ℝ)-a.e)^2*(801/800)) (by norm_num))
    (XA.mix XB (by norm_num) (by norm_num) (by norm_num) t0 t1 (by norm_num)) (by norm_num) le_rfl he (add_nonneg (mul_nonneg u0 k1) (mul_nonneg t0 k2))
    (add_nonneg (add_nonneg (mul_nonneg u0 k3) (mul_nonneg t0 k4)) (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (try simp only [ww, refund]); push_cast; linarith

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

section
variable (z : NumN)
def ngap1 : ℚ := nuq - z.n
def ngap2 : ℚ := nuq + dnu - 68/25*(49/500-z.e) - (z.n + z.m)
def ngap3 : ℚ := cQ - (z.c0 + z.c1 + z.c2 + 9*z.n)
end

def PairN (a b : NumN) : Prop :=
  (b.e < a.e ∧ 0 ≤ a.n ∧ 0 ≤ b.n ∧ 0 ≤ a.m ∧ 0 ≤ b.m ∧ 0 ≤ a.c0+a.c1+a.c2 ∧ 0 ≤ b.c0+b.c1+b.c2) ∧
  quadOK (ngap1 a) (ngap1 b) (CQ*(b.e-a.e)^2) ∧ quadOK (ngap2 a) (ngap2 b) (CQ*(b.e-a.e)^2) ∧ quadOK (ngap3 a) (ngap3 b) (18*CQ*(b.e-a.e)^2)
instance (a b : NumN) : Decidable (PairN a b) := by unfold PairN; infer_instance

theorem betweenN {a b : NumN} (A : NodeN a) (B : NodeN b) (h : PairN a b) {e : ℝ} (he : 0 < e) (h1 : (b.e:ℝ) ≤ e) (h2 : e ≤ a.e) (extra : Extra e he) (h0 : 0 ≤ refund e) (hg : HeldGate e he) : HeldN e he := by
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
  have g0 : (0:ℝ) ≤ CQ*(t*(1-t)*((b.e:ℝ)-a.e)^2) := mul_nonneg CQ0 (mul_nonneg s (sq_nonneg _))
  have k7 := add_nonneg (mul_nonneg u0 k5) (mul_nonneg t0 k6)
  simp only [ngap1, ngap2, ngap3] at q1 q2 q3
  push_cast at q1 q2 q3
  have A' : NoiseCert 3 1 4 79 9 12 2 (a.e:ℝ) CQ a.n a.m ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 0) ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 1) ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 2) := A
  have B' : NoiseCert 3 1 4 79 9 12 2 (b.e:ℝ) CQ b.n b.m ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 0) ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 1) ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 2) := B
  refine HeldN.of (NoiseCert.mix (D := CQ*(t*(1-t)*((b.e:ℝ)-a.e)^2)) A' B' t0 t1 CQ0 le_rfl) le_rfl he
    (add_nonneg (add_nonneg (mul_nonneg u0 k1) (mul_nonneg t0 k2)) g0) (add_nonneg (mul_nonneg u0 k3) (mul_nonneg t0 k4)) ?_ ?_ ?_ ?_ extra h0 hg
  all_goals (try unfold refund)
  all_goals (try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]); push_cast; linarith

end
end Theory.KitaevCut.Count.Interval98
