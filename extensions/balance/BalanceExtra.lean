import BalanceMix
import DualBlock
import DualRaw

/-! Interpolating the three-bit correction preserves the corrected noise bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Count.Balance
open Finset Window Cert
open Lift (NumN quadOK weight)
noncomputable section

def Plus (z : NumN) : Prop :=
  Nonempty (DualCert 3 1 4 67 9 12 2 (z.e:ℝ) CQ z.n z.m z.c0 z.c1 z.c2 Dual.fixed) ∧ 0 ≤ z.m

theorem Plus.of {r : RawN} {d : Layout} {Z : Block.Code} (G : r.DualGood d Z) (h : r.K = 67 ∧ 0 ≤ r.dν) (hC : (r.C:ℚ)/2^44 = CQ) : Plus r.liftNum := by
  have e1 : ((r.liftNum.e : ℚ):ℝ) = r.ε := by simp only [RawN.liftNum, RawN.ε]; push_cast; rfl
  have e2 : ((r.liftNum.n : ℚ):ℝ) = r.νq/2^44 := by simp only [RawN.liftNum]; push_cast; rfl
  have e3 : ((r.liftNum.m : ℚ):ℝ) = r.dν/2^44 := by simp only [RawN.liftNum]; push_cast; rfl
  have e4 : ((r.liftNum.c0 : ℚ):ℝ) = r.νq/2^44 := by simp only [RawN.liftNum]; push_cast; rfl
  have e5 : ((r.liftNum.c1 : ℚ):ℝ) = r.c1/2^44 := by simp only [RawN.liftNum]; push_cast; rfl
  have e6 : ((r.liftNum.c2 : ℚ):ℝ) = r.c2/2^44 := by simp only [RawN.liftNum]; push_cast; rfl
  have e7 : ((CQ : ℚ):ℝ) = r.C/2^44 := by rw [← hC]; push_cast; rfl
  rw [Plus, e1, e2, e3, e4, e5, e6, e7]
  have A := (RawN.dualSmall G).cert
  rw [h.1] at A
  exact ⟨⟨A⟩, div_nonneg (by exact_mod_cast h.2) (by norm_num)⟩


theorem extra_of {t e ν δ c₀ c₁ c₂ : ℝ} (he : 0 < e)
    (A : DualCert 3 1 4 67 9 12 2 e CQ ν δ c₀ c₁ c₂ Dual.fixed)
    (hd : 0 ≤ δ)
    (nn : ν ≤ (nuq₁ t)) (pp : ν + δ ≤ (nuq₁ t)+(dnu₁ t))
    (cc : c₀+c₁+c₂+10*ν+δ ≤ (cQ₁ t)) : Extra e he t := by
  intro s B M hs hM b hb ψ hψ
  refine (Dual.paid_noise A (by decide) hd he CQ0 hs hM hb ψ hψ).trans
    (add_le_add (add_le_add (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) le_rfl) le_rfl)
  have m := blk_memD (s := s) (B := B) (b:ℤ) x
  have h := add_le_add (mul_le_mul_of_nonneg_right nn (sub_nonneg.mpr m.2))
    (mul_le_mul_of_nonneg_right pp m.1)
  linarith only [h, cc]


def matchesP (a : NumN) (p : Profile) : Prop :=
  p.ν₁ = a.n ∧ p.δ₁ = a.m ∧ p.c₁ = a.c0+a.c1+a.c2+10*a.n + a.m ∧
  0 ≤ a.n ∧ 0 ≤ a.m ∧ 0 ≤ a.c0+a.c1+a.c2
instance (a : NumN) (p : Profile) : Decidable (matchesP a p) := by unfold matchesP; infer_instance

def PairP (a b : NumN) : Prop :=
  a.e = 101/1000 ∧ b.e = 1/10 ∧ matchesP a P ∧ matchesP b Q₀
instance (a b : NumN) : Decidable (PairP a b) := by unfold PairP; infer_instance

theorem betweenP {a b : NumN} (A : Plus a) (B : Plus b) (h : PairP a b)
    {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (he : 0 < coupling t) : Extra (coupling t) he t := by
  obtain ⟨ha,hb,⟨a1,a2,a3,_⟩,⟨b1,b2,b3,_⟩⟩ := h
  have z : (1-t)*(a.e:ℝ)+t*b.e = coupling t := by rw [ha,hb,coupling]; push_cast; rfl
  revert he
  rw [← z]
  intro he
  obtain ⟨⟨A⟩, sa⟩ := A
  obtain ⟨⟨B⟩, sb⟩ := B
  have u0 : 0 ≤ 1-t := by linarith
  let A' : DualCert 3 1 4 67 9 12 2 (a.e:ℝ) CQ a.n a.m ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 0) ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 1) ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 2) Dual.fixed := A
  let B' : DualCert 3 1 4 67 9 12 2 (b.e:ℝ) CQ b.n b.m ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 0) ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 1) ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 2) Dual.fixed := B

  intro s blocks M hs hM j hj
  refine extra_of (t := t) he (DualCert.mix (D := CQ*(t*(1-t)*((b.e:ℝ)-a.e)^2)) A' B'
    t0 t1 CQ0 le_rfl) ?_ ?_ ?_ ?_ hs hM hj
  · exact add_nonneg (mul_nonneg u0 (by exact_mod_cast sa)) (mul_nonneg t0 (by exact_mod_cast sb))
  all_goals
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, nuq₁, dnu₁, cQ₁,
      blend, mulN, a1,a2,a3,b1,b2,b3,ha,hb]
    push_cast
    linarith only

end
end Theory.KitaevCut.Count.Balance
