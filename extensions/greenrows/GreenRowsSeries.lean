import GreenRatio
import SurvivalState

/-!
# Quadratic matrix pencils and their inverse coefficients
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.GreenRows
open Survival UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Z V : Matrix ι ι ℝ} {C : ℕ → Matrix ι ι ℝ} {P : ℕ → ℝ}

def pencil (Z V : Matrix ι ι ℝ) (t : ℝ) := Z + t • V + t^2 • (1 : Matrix ι ι ℝ)

def series (m : ℕ) (C : ℕ → Matrix ι ι ℝ) (t : ℝ) :=
  ∑ i ∈ Finset.range (m+1), t^i • C i

def shift (C : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 0
  | j+1 => C j

def green (m : ℕ) (C : ℕ → Matrix ι ι ℝ) (P : ℕ → ℝ) (t : ℝ) :=
  (Green.poly m P t)⁻¹ • series m C t

structure Table (Z V : Matrix ι ι ℝ) (m : ℕ) (C : ℕ → Matrix ι ι ℝ) (P : ℕ → ℝ) : Prop where
  den : Green.Den m P
  high : C m = 0
  next : shift C m = 0
  recurs : ∀ i ≤ m, Z * C i + V * shift C i + shift (shift C) i = P i • (1 : Matrix ι ι ℝ)
  positive : ∀ i ≤ m, ∀ a b, 0 ≤ C i a b
  step : ∀ i < m, ∀ a b, C (i+1) a b * P i ≤ C i a b * P (i+1)

omit [Fintype ι] [DecidableEq ι] in
theorem series_shift (hh : C m = 0) (t : ℝ) :
    series m (shift C) t = t • series m C t := by
  rw [series,Finset.sum_range_succ',shift,smul_zero,add_zero,series,
    Finset.sum_range_succ,hh,smul_zero,add_zero,Finset.smul_sum]
  simp only [shift,smul_smul,pow_succ']

theorem Table.evaluate (h : Table Z V m C P) (t : ℝ) :
    pencil Z V t * series m C t = Green.poly m P t • (1 : Matrix ι ι ℝ) := by
  have e : Z * series m C t + V * series m (shift C) t + series m (shift (shift C)) t =
      Green.poly m P t • (1 : Matrix ι ι ℝ) := by
    simp only [series,Matrix.mul_sum,Matrix.mul_smul,Green.poly,Finset.sum_smul,
      ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h.recurs i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),smul_smul,mul_comm]
  rw [series_shift h.next,series_shift h.high,smul_smul,← sq,Matrix.mul_smul] at e
  rw [pencil,Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul]
  exact e

theorem Table.right (h : Table Z V m C P) (ht : 0 < t) :
    pencil Z V t * green m C P t = 1 := by
  rw [green,Matrix.mul_smul,h.evaluate,inv_smul_smul₀ (h.den.value ht).ne']

omit [Fintype ι] [DecidableEq ι] in
theorem green_entry (m : ℕ) (C : ℕ → Matrix ι ι ℝ) (P : ℕ → ℝ) (t : ℝ) (a b : ι) :
    green m C P t a b = Green.poly m (fun j => C j a b) t / Green.poly m P t := by
  rw [green,Matrix.smul_apply,smul_eq_mul,← div_eq_inv_mul]
  simp only [series,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Green.poly,mul_comm]

theorem Table.nonneg (h : Table Z V m C P) (ht : 0 < t) (i j : ι) :
    0 ≤ green m C P t i j := by
  rw [green_entry]
  refine div_nonneg (Finset.sum_nonneg fun k hk => ?_) (h.den.value ht).le
  exact mul_nonneg (h.positive k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) i j)
    (pow_nonneg ht.le k)

theorem Table.order (h : Table Z V m C P) (ha : 0 < a) (hab : a ≤ b) (i j : ι) :
    green m C P b i j ≤ green m C P a i j := by
  rw [green_entry,green_entry]
  have g : Green.Ratio m (fun k => C k i j) P :=
    ⟨h.den,fun _ hk => h.positive _ hk i j,fun _ hk => h.step _ hk i j⟩
  exact g.order ha hab

end
end Theory.KitaevPauli.Ring.GreenRows
