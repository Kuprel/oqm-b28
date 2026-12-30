import InsetStrictGainReal
import InsetStrictStoreError

/-!
# The error in one coefficient of the derivative change estimate
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Finset Matrix
open Guard (Rows)
noncomputable section

structure Fits (n : ℕ) (D : Data) (U f : C (n+2)) (A B : Update n) : Prop where
  input : ∀ i, |U i - reading D.U i| ≤ 1/2^110
  output : ∀ i, |f i - reading D.out i| ≤ 1/2^110
  zero : ∀ i k, |A i k - move D.A i k| ≤ 1/2^110
  one : ∀ i k, |B i k - move D.B i k| ≤ 1/2^110

variable {n d : ℕ} {D : Data} {f U : C (n+2)} {A B : Update n}

theorem form_error {S T : Rows} {A : Update n} (hn : n ≤ 2^11)
    (hs : Good n n S) (ht : Good n (n+2) T)
    (ha : ∀ i k, |A i k - move T i k| ≤ 1/2^110) (i j : Input n) :
    |Defect.value (formAt n S) (A i) (A j) - Defect.value (formAt n S) (move T i) (move T j)|
       ≤ 2^13*(2^13*(8192*(384*((1:ℝ)/2^110)))) := by
  have he (i j : Fin n) : |formAt n S i j| ≤ 8192 := by
    rw [formAt,Matrix.of_apply]
    exact (reading_limit (hs i.val i.isLt) j).trans (by norm_num : (8:ℝ)≤8192)
  have hv (i : Input n) (k : Fin n) : |move T i k| ≤ 128 :=
    (reading_limit (ht k.val k.isLt) i).trans (by norm_num)
  exact StrictStorage.value_control (by simp;omega) he (hv i) (hv j) (by norm_num) (by positivity)
    (ha i) (ha j)

theorem two_error {v : C n} {x : ℕ} (hx : size n x = true)
    (hv : ∀ i, |v i - reading x i| ≤ 1/2^110) (i j : Fin n) :
    |v i * v j - reading x i * reading x j| ≤ 384 * (1/2^110) :=
  StrictStorage.pair_abs ((reading_limit hx i).trans (by norm_num))
    ((reading_limit hx j).trans (by norm_num)) (by norm_num) (hv i) (hv j)

theorem Certified.error (h : Certified d n D) (ha : Fits n D U f A B) (i j : Input n) :
    |StrictGain.noise n D U f A B i j| ≤ 1/2^60 := by
  obtain ⟨hA,hB,hs,ht,_⟩ := h.forms
  have hn : n ≤ 2^11 := by have := h.small;omega
  have h₀ := abs_le.mp (form_error hn hs hA ha.zero i j)
  have h₁ := abs_le.mp (form_error hn ht hB ha.one i j)
  have h₂ := abs_le.mp (two_error h.vectors.1 ha.input i j)
  have h₃ := abs_le.mp (two_error h.vectors.2.1 ha.output i j)
  have h₄ := abs_le.mp (h.noise i j)
  unfold StrictGain.noise at h₄ ⊢
  rw [abs_le]
  constructor <;> linarith only [h₀,h₁,h₂,h₃,h₄]

end
end Theory.KitaevCut.Inset.Machine.StrictGain
