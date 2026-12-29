import LocalizedMix
import FieldBlock

/-! Interpolating the additional diagonal term preserves the corrected noise bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Count.Localized
open Finset Window Cert
open Lift (NumN quadOK weight)
noncomputable section

def Plus (z : NumN) : Prop :=
  ∃ N : FieldCert 3 1 4 79 9 12 2 (z.e:ℝ) CQ z.n z.m z.c0 z.c1 z.c2,
    ∀ x < 2^(12+3), ∀ y < 2^(12+3),
      touch (1+z.e) 12 x y + surcharge z.e 12 x y ≤ N.T x y

theorem Plus.of {r : RawN} {d : Layout} (G : r.FieldGood d) (upper : r.Includes) (h : r.K ≤ 79) (hC : (r.C:ℚ)/2^44 = CQ) : Plus r.liftNum := by
  have e1 : ((r.liftNum.e : ℚ):ℝ) = r.ε := by simp only [RawN.liftNum, RawN.ε]; push_cast; rfl
  have e2 : ((r.liftNum.n : ℚ):ℝ) = r.νq/2^44 := by simp only [RawN.liftNum]; push_cast; rfl
  have e3 : ((r.liftNum.m : ℚ):ℝ) = r.dν/2^44 := by simp only [RawN.liftNum]; push_cast; rfl
  have e4 : ((r.liftNum.c0 : ℚ):ℝ) = r.νq/2^44 := by simp only [RawN.liftNum]; push_cast; rfl
  have e5 : ((r.liftNum.c1 : ℚ):ℝ) = r.c1/2^44 := by simp only [RawN.liftNum]; push_cast; rfl
  have e6 : ((r.liftNum.c2 : ℚ):ℝ) = r.c2/2^44 := by simp only [RawN.liftNum]; push_cast; rfl
  have e7 : ((CQ : ℚ):ℝ) = r.C/2^44 := by rw [← hC]; push_cast; rfl
  rw [Plus, e1, e2, e3, e4, e5, e6, e7]
  exact ⟨(RawN.fieldSmall G).cert.pad h, RawN.fieldStrong G upper⟩


theorem extra_of {e ν δ c₀ c₁ c₂ : ℝ} (he : 0 < e)
    (A : FieldCert 3 1 4 79 9 12 2 e CQ ν δ c₀ c₁ c₂)
    (strong : ∀ x < 2^(12+3), ∀ y < 2^(12+3),
      touch (1+e) 12 x y + surcharge e 12 x y ≤ A.T x y)
    (nn : ν ≤ nuq₁) (pp : ν + (δ-5) ≤ nuq₁+(dnu₁-refund e))
    (cc : c₀+c₁+c₂+9*ν ≤ cQ₁) : Extra e he := by
  intro s B M hs hM b hb ψ hψ
  refine (field_noise A strong le_rfl he CQ0 hs hM hb ψ hψ).trans
    (add_le_add (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) le_rfl)
  have m := blk_memD (s := s) (B := B) (b:ℤ) x
  have h := add_le_add (mul_le_mul_of_nonneg_right nn (sub_nonneg.mpr m.2))
    (mul_le_mul_of_nonneg_right pp m.1)
  linarith only [h, cc]

theorem surcharge_mix (a b t : ℝ) (x y : ℕ) :
    surcharge ((1-t)*a+t*b) 12 x y =
    (1-t)*surcharge a 12 x y + t*surcharge b 12 x y := by
  simp only [surcharge, credit]
  split_ifs <;> ring

section
variable (z : NumN)
def pgap1 : ℚ := nuq₁ - z.n
def pgap2 : ℚ := nuq₁ + dnu₁ - 68/25*(47/500-z.e) - (z.n + (z.m - 5))
def pgap3 : ℚ := cQ₁ - (z.c0 + z.c1 + z.c2 + 9*z.n)
end

def PairP (a b : NumN) : Prop :=
  b.e < a.e ∧ quadOK (pgap1 a) (pgap1 b) (CQ*(b.e-a.e)^2) ∧
    quadOK (pgap2 a) (pgap2 b) (CQ*(b.e-a.e)^2) ∧
    quadOK (pgap3 a) (pgap3 b) (18*CQ*(b.e-a.e)^2)
instance (a b : NumN) : Decidable (PairP a b) := by unfold PairP; infer_instance

theorem betweenP {a b : NumN} (A : Plus a) (B : Plus b) (h : PairP a b) {e : ℝ}
    (he : 0 < e) (h1 : (b.e:ℝ) ≤ e) (h2 : e ≤ a.e) : Extra e he := by
  obtain ⟨order, q1, q2, q3⟩ := h
  obtain ⟨t, t0, t1, rfl⟩ := weight (by exact_mod_cast order : (b.e:ℝ) < a.e) h1 h2
  obtain ⟨A, sa⟩ := A
  obtain ⟨B, sb⟩ := B
  have u0 : 0 ≤ 1-t := by linarith
  have q1 := q1.real t0 t1
  have q2 := q2.real t0 t1
  have q3 := q3.real t0 t1
  simp only [pgap1, pgap2, pgap3] at q1 q2 q3
  push_cast at q1 q2 q3
  let A' : FieldCert 3 1 4 79 9 12 2 (a.e:ℝ) CQ a.n a.m ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 0) ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 1) ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 2) := A
  let B' : FieldCert 3 1 4 79 9 12 2 (b.e:ℝ) CQ b.n b.m ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 0) ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 1) ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 2) := B

  intro s blocks M hs hM j hj
  refine extra_of he (FieldCert.mix (D := CQ*(t*(1-t)*((b.e:ℝ)-a.e)^2)) A' B'
    t0 t1 CQ0 le_rfl) ?_ ?_ ?_ ?_ hs hM hj
  · intro x hx y hy
    rw [touch_mix, surcharge_mix]
    change _ ≤ (1-t)*A.T x y + t*B.T x y
    linarith only [mul_le_mul_of_nonneg_left (sa x hx y hy) u0,
      mul_le_mul_of_nonneg_left (sb x hx y hy) t0]
  all_goals (try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
  all_goals (try unfold refund)
  all_goals push_cast; linarith only [q1, q2, q3]

end
end Theory.KitaevCut.Count.Localized
