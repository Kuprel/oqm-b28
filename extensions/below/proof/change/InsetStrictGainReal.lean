import InsetStrictGainStep

/-!
# The certificates in real coordinates
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Finset Matrix
open Guard (Rows)
noncomputable section

abbrev C (n : ℕ) := Fin n → ℝ
abbrev H (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Input (n : ℕ) := Fin (n+2)
abbrev Update (n : ℕ) := Input n → C n

def real (x : ℤ) := (x : ℝ)/2^112
def reading (x : ℕ) {n : ℕ} (i : Fin n) := real (cell x i)
def formAt (n : ℕ) (S : Rows) : H n := Matrix.of fun i j => reading (S i) j
def move (A : Rows) {n : ℕ} (i : Input n) : C n := fun k => reading (A k) i
def liftAt (n : ℕ) (S : Rows) : H (n+2) :=
  Matrix.of fun i j => real (atCell n S i j)
def gramAt (n : ℕ) (L : Rows) : H n :=
  Matrix.of fun i j => ∑ k : Fin n, reading (L k) i * reading (L k) j

variable {n d : ℕ} {D : Data}

theorem real_limit {x : ℤ} (h : |x| ≤ 2^115) : |real x| ≤ 8 := by
  rw [real,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^112),← Int.cast_abs]
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast (show |x| ≤ 8 * 2^112 by exact h.trans (by decide))

theorem reading_limit {x : ℕ} (h : size n x = true) (i : Fin n) : |reading x i| ≤ 8 :=
  real_limit (cell_limit h i.isLt)

theorem square_real (A : Rows) (i j : Fin n) :
    (square n A i j : ℝ)/2^224 = gramAt n A i j := by
  rw [square,← Fin.sum_univ_eq_sum_range,Int.cast_sum,Finset.sum_div,gramAt,Matrix.of_apply]
  apply sum_congr rfl
  intro k _
  simp only [Int.cast_mul,reading,real]
  ring

theorem times_real (A S : Rows) (i : Input n) (k : Fin n) :
    (times n A S i k:ℝ)/2^224 = ∑ l : Fin n, move A i l * formAt n S l k := by
  rw [times,← Fin.sum_univ_eq_sum_range,Int.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro l _
  simp only [move,formAt,Matrix.of_apply,reading,real,Int.cast_mul]
  ring

theorem form_real (A S : Rows) (i j : Input n) :
    (form n A S i j : ℝ)/2^336 =
      Defect.value (formAt n S) (move A i) (move A j) := by
  rw [form,← Fin.sum_univ_eq_sum_range,Int.cast_sum,Finset.sum_div,Defect.value,sum_comm]
  apply sum_congr rfl
  intro k _
  rw [Int.cast_mul,← Finset.sum_mul,← times_real]
  unfold move reading real
  ring

theorem Certified.bottom (h : Certified d n D) (i j : Fin d) :
    |formAt d D.current i j - gramAt d D.clear i j -
      if i = j then (1:ℝ)/2^40 else 0| ≤ 1/2^51 := by
  have h₁ : |(StrictGain.bottom d D.current D.clear i j:ℝ)| ≤ 2^173 := by
    exact_mod_cast h.initial_limit i.isLt j.isLt
  have hh : |(StrictGain.bottom d D.current D.clear i j:ℝ)/2^224| ≤ 1/2^51 := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^224)]
    exact (div_le_div_of_nonneg_right h₁ (by positivity : (0:ℝ)≤2^224)).trans (by norm_num)
  rw [← square_real]
  convert hh using 2
  simp only [StrictGain.bottom,formAt,Matrix.of_apply,reading,real,Int.cast_sub,Int.cast_mul,
    Int.cast_pow,Int.cast_ofNat,Int.cast_ite,Int.cast_zero,Fin.val_inj]
  split <;> ring

def noise (n : ℕ) (D : Data) (U f : C (n+2)) (A B : Update n)
    (i j : Input n) : ℝ :=
  U i*U j - f i*f j - gramAt (n+2) D.factor i j -
    Defect.value (formAt n D.start) (A i) (A j) + liftAt n D.current i j -
    Defect.value (formAt n D.stop) (B i) (B j) - if i = j then 1/2^49 else 0

theorem Certified.noise (h : Certified d n D) (i j : Input n) :
    |StrictGain.noise n D (reading D.U) (reading D.out) (move D.A) (move D.B) i j| ≤ 1/2^62 := by
  have h₁ : |(change n D i j:ℝ)| ≤ 2^274 := by exact_mod_cast h.change_limit i.isLt j.isLt
  have hh : |(change n D i j:ℝ)/2^336| ≤ 1/2^62 := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^336)]
    exact (div_le_div_of_nonneg_right h₁ (by positivity : (0:ℝ)≤2^336)).trans (by norm_num)
  rw [StrictGain.noise,← square_real,← form_real,← form_real]
  convert hh using 2
  simp only [change,liftAt,Matrix.of_apply,reading,real,Int.cast_sub,Int.cast_add,Int.cast_mul,
    Int.cast_pow,Int.cast_ofNat,Int.cast_ite,Int.cast_zero,Fin.val_inj]
  split <;> ring

end
end Theory.KitaevCut.Inset.Machine.StrictGain
