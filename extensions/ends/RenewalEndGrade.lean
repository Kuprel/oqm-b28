import RenewalVacancy

/-!
# Keeping just the relevant parity in each matrix

The sign of a split entry is the product of the signs of the two
coordinates and the middle word. After extracting the left vacuum,
an odd perturbation on the right has zero quadratic form.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin
noncomputable section

def Pure (s : ℝ) (h : Series) : Prop := grade h = s • h

variable {s t : ℝ} {h f : Series}

theorem Pure.at_word (hh : Pure s h) (w : Word) : sign w * h w = s * h w :=
  congrFun hh w

theorem Pure.weight (hh : Pure s h) (r : ℝ) : Pure s (coord r h) := by
  funext w
  simp only [grade,coord,Pi.smul_apply,smul_eq_mul]
  rw [_root_.mul_left_comm,hh.at_word,_root_.mul_left_comm]

theorem Pure.conv (hh : Pure s h) (hf : Pure t f) : Pure (s*t) (h ⋆ᵣ f) := by
  unfold Pure at *
  rw [grade_mul,hh,hf,Renewal.smul_mul,Renewal.mul_smul,smul_smul]

theorem Pure.letter (w : Word) : Pure (sign w) (Ends.letter w) := by
  funext v
  by_cases he : w = v <;> simp [grade,letter_apply,he]

theorem Pure.agree (hh : Pure s h) (hf : Pure t f) (n : ℕ)
    (hz : along n h f ≠ 0) : s = t := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (s-t) * along n h f = 0 from ?_)).resolve_right hz
  have h0 : (s-t) • (h * f) = 0 := by
    funext w
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.zero_apply]
    rw [_root_.sub_mul,← _root_.mul_assoc,← hh.at_word,_root_.mul_left_comm t,
      ← hf.at_word]
    ring
  change (s-t) * nodes n (h*f) = 0
  rw [← nodes_smul,h0,node_sum]
  simp

variable {I J : Type} {p : I → Series} {q : J → Series}
variable {σ : I → ℝ} {τ : J → ℝ}

def Sector (σ : I → ℝ) (τ : J → ℝ) (s : ℝ) (X : Matrix I J ℝ) :=
  ∀ i j, X i j ≠ 0 → σ i * τ j = s

theorem sign_square (w : Word) : sign w * sign w = 1 := by
  induction w with
  | nil => simp [sign]
  | cons i w ih => cases i <;> simp [sign,ih]

theorem sector (hp : ∀ i, Pure (σ i) (p i)) (hq : ∀ j, Pure (τ j) (q j))
    (hh : Pure s h) (n : ℕ) (w : Word) :
    Sector σ τ (s * sign w) (split (along n h) p q w) := by
  intro i j hij
  have he := hh.agree ((hp i).conv ((Pure.letter w).conv (hq j))) n hij
  rw [he]
  calc
    _ = σ i * τ j * (sign w * sign w) := by rw [sign_square,mul_one]
    _ = _ := by ring

variable [Fintype I] [Fintype J] {l : Matrix Unit I ℝ}

def OffBlock (τ : J → ℝ) (P : Matrix J J ℝ) := ∀ i j, τ i = τ j → P i j = 0

omit [Fintype I] in
theorem vanish {x : Matrix Unit J ℝ} {P : Matrix J J ℝ}
    (hx : Sector (fun _ => 1) τ t x) (hp : OffBlock τ P) :
    box (1 : Matrix Unit Unit ℝ) P x = 0 := by
  simp only [box,Matrix.mul_one,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.transpose_apply,Fintype.sum_unique]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hi : x () i = 0
  · simp [hi]
  by_cases hj : x () j = 0
  · simp [hj]
  have he : τ j = τ i := by simpa using (hx () j hj).trans (hx () i hi).symm
  simp [hp j i he]

theorem off_zero (hl : Reads l p) (hq : ∀ j, Pure (τ j) (q j))
    (hh : Pure s h) (n : ℕ) {P : Matrix J J ℝ} (hp : OffBlock τ P) :
    value (split (along n h) p q) (unitForm l) P = 0 := by
  funext w
  have hx : box (unitForm l) P (split (along n h) p q w) =
      box (1 : Matrix Unit Unit ℝ) P (l * split (along n h) p q w) := by
    simp only [unitForm,pull,box,Matrix.transpose_mul,Matrix.mul_assoc,
      Matrix.mul_one]
  unfold Reads at hl
  rw [value,hx,split_map_left,hl]
  refine vanish (t := s * sign w) ?_ hp
  exact sector (p := fun _ : Unit => empty) (σ := fun _ => 1) (fun _ => by simp [Pure]) hq hh n w

end
end Theory.KitaevCut.Renewal.Ends
