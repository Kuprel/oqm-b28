import FieldSmall
import Kitaev.Cut.Data
import CreditTouch

/-! Encode the two end operators on six-bit windows. All identities are checked
on integers before casting to the real, normalized operators. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Cert
open Finset Block Window

structure Layout where
  (Ua Ub Fa Fb : Code)

namespace Layout

def a (K : Code) (x y : ℕ) : ℤ :=
  if x%2 = y%2 then iM 52 51 K (x/2) (y/2) else 0
def b (K : Code) (x y : ℕ) : ℤ :=
  if x/2^5 = y/2^5 then iM 52 51 K (x%2^5) (y%2^5) else 0
def j (K : Code) (x y : ℕ) : ℤ :=
  if x/2^5 = y/2^5 then (sg (x%2^5) 4 - sg (y%2^5) 4) * iM 52 51 K (x%2^5) (y%2^5) else 0

structure Fits (d : Layout) (r : RawN) : Prop where
  sa : ∀ i < 2^5, ∀ k < 2^5, iM 52 51 r.La (i ^^^ 1) (k ^^^ 1) = iM 52 51 r.La k i
  sb : ∀ i < 2^5, ∀ k < 2^5, iM 52 51 r.Lb i k = -iM 52 51 r.Lb k i
  ua : ∀ x < 2^6, ∀ y < 2^6, iM 52 51 d.Ua x y = a r.La x y
  ub : ∀ x < 2^6, ∀ y < 2^6, iM 52 51 d.Ub x y = b r.Lb x y
  fa : ∀ x < 2^6, ∀ y < 2^6, iM 53 52 d.Fa x y =
    sg x 0 * a r.La x y + sg y 0 * a r.La y x
  fb : ∀ x < 2^6, ∀ y < 2^6, iM 53 52 d.Fb x y = j r.Lb (x ^^^ (1 <<< 5)) y
  ya : ∀ i < 2^6, ∀ k < 2^6, iM 104 103 r.Ya i k = ∑ z ∈ range (2^6), iM 52 51 d.Ua z i * iM 52 51 d.Ua z k
  yb : ∀ i < 2^6, ∀ k < 2^6, iM 104 103 r.Yb i k = ∑ z ∈ range (2^6), iM 52 51 d.Ub z i * iM 52 51 d.Ub z k

noncomputable def normalized (C : ℤ) (K : Code) : Mat :=
  fun i k => Cert.mk 52 51 44 K i k / (C/2^44)

variable {d : Layout} {r : RawN} {x y : ℕ}

theorem Fits.left (h : d.Fits r) (hC : 0 < r.C) (hx : x < 2^6) (hy : y < 2^6) :
    Cert.mk 53 52 44 d.Fa x y = (r.C/2^44 : ℝ) *
      (rgt 6 (Field.linL (normalized r.C r.La)) x y + rgt 6 (Field.linL (normalized r.C r.La)) y x)
      := by
  simp only [rgt, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, ite_true,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Field.linL, lft, normalized, Cert.mk, h.fa x hx y hy, a]
  have hc : (0 : ℝ) < r.C := by exact_mod_cast hC
  split_ifs <;> push_cast <;> simp only [sg_eq] <;> field_simp <;> ring

theorem Fits.right (h : d.Fits r) (hC : 0 < r.C) (hx : x < 2^6) (hy : y < 2^6) :
    Cert.mk 53 52 44 d.Fb x y = (r.C/2^44 : ℝ) * Field.linR (normalized r.C r.Lb) x y := by
  have hc : (0 : ℝ) < r.C := by exact_mod_cast hC
  simp only [Field.linR, Field.lin, Field.jump, rgt, normalized, Cert.mk, h.fb x hx y hy, j]
  split_ifs <;> push_cast <;> (try simp only [sg_eq]) <;> field_simp ; ring

theorem Fits.left_sq (h : d.Fits r) (hC : 0 < r.C) (hx : x < 2^6) (hy : y < 2^6) :
    Cert.mk 104 103 88 r.Ya x y = (r.C/2^44 : ℝ)^2 * rgt 6 (Field.sqL (normalized r.C r.La)) x y := by
  have hc : (0 : ℝ) < r.C := by exact_mod_cast hC
  simp only [Cert.mk, h.ya x hx y hy, rgt, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy,
    ↓reduceIte, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Field.sqL,
    Int.cast_sum, sum_div, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [h.ua z (mem_range.mp hz) x hx, h.ua z (mem_range.mp hz) y hy]
  simp only [a, lft, normalized, Cert.mk]
  split_ifs <;> push_cast <;> field_simp <;> ring

theorem Fits.right_sq (h : d.Fits r) (hC : 0 < r.C) (hx : x < 2^6) (hy : y < 2^6) :
    Cert.mk 104 103 88 r.Yb x y = (r.C/2^44 : ℝ)^2 * Field.sqR (normalized r.C r.Lb) x y := by
  have hc : (0 : ℝ) < r.C := by exact_mod_cast hC
  simp only [Cert.mk, h.yb x hx y hy, Field.sqR, Field.sq, Int.cast_sum, sum_div, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [h.ub z (mem_range.mp hz) x hx, h.ub z (mem_range.mp hz) y hy]
  simp only [b, rgt, normalized, Cert.mk]
  split_ifs <;> push_cast <;> field_simp <;> ring

theorem restore {w : ℕ} (f A : Mat) (h : Psd w (fun i k => A i k - f i k + f k i)) :
    Psd w A := by
  intro φ
  have e : ∑ i ∈ range (2^w), ∑ k ∈ range (2^w), f k i * (φ i * φ k) =
      ∑ i ∈ range (2^w), ∑ k ∈ range (2^w), f i k * (φ i * φ k) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [mul_comm (φ k)]
  simpa only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, e, sub_add_cancel] using h φ

end Layout
end Theory.KitaevCut.Cert
