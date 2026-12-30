import RenewalConcatPair

/-!
# Splitting in the weighted coordinates

Weighting a product weights each of its factors. Thus the input
matching columns have weights r to the length and the output columns
have reciprocal weights.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Galerkin Transfer
noncomputable section

variable {r : ℝ} {n : ℕ} {u : Series}

theorem coord_smul (r a : ℝ) (f : Series) : coord r (a • f) = a • coord r f := by
  funext w
  simp only [coord,Pi.smul_apply,smul_eq_mul,_root_.mul_left_comm]

theorem coord_tail (r : ℝ) (i : Bool) (f : Series) :
    tailAt i (coord r f) = r • coord r (tailAt i f) := by
  funext w
  simp only [tailAt,coord,Pi.smul_apply,smul_eq_mul,List.length_cons,pow_succ]
  ring

theorem coord_cat (r : ℝ) (f g : Series) :
    coord r (f ⋆ᵣ g) = coord r f ⋆ᵣ coord r g := by
  funext w
  induction w generalizing f with
  | nil => simp [coord]
  | cons i w ih =>
    conv_rhs => rw [mul]
    rw [coord_tail,Renewal.smul_mul]
    have hz := ih (tailAt i f)
    rw [Pi.smul_apply,smul_eq_mul,← hz]
    simp only [coord,mul,List.length_cons,List.length_nil,
      pow_zero,pow_succ]
    ring

theorem coord_letter (r : ℝ) (w : Word) :
    coord r (letter w) = r ^ w.length • letter w := by
  funext v
  by_cases hw : w = v <;> simp [coord,letter_apply,hw]

theorem coord_cancel (hr : r ≠ 0) (p : Series) : coord r (coord r⁻¹ p) = p := by
  funext w
  simp only [coord,← _root_.mul_assoc,← mul_pow,mul_inv_cancel₀ hr,one_pow,one_mul]

theorem coord_along (n : ℕ) (r : ℝ) (u f : Series) :
    along n (coord r u) f = along n u (coord r f) := by
  rw [along_eq,along_eq]
  congr 1
  funext w
  simp only [coord,Pi.mul_apply]
  ring

theorem coord_mask (r : ℝ) (m : Word → Bool) (f : Series) :
    coord r (mask m f) = mask m (coord r f) := by
  funext w
  by_cases hw : m w <;> simp [coord,mask,hw]

theorem pair_along (h : Stops n u) (r : ℝ) (v : Series) :
    pair r u v = along n (coord r u) (coord r v) := by
  have hh : Stops n (coord r u * coord r v) := by
    intro w hw
    simp [coord,h w hw]
  exact hh.total.symm

def ends (r : ℝ) (p q u : Series) :=
  peel true (reflected (coord r q)) (peel false (coord r p) u)

theorem ends_eq (h : Stops n u) (r : ℝ) (p q : Series) (w : Word) :
    coord r (ends r p q u) w = along n (coord r u) (p ⋆ᵣ letter w ⋆ᵣ q) := by
  rw [coord_along,coord_cat,coord_cat,coord_letter,Renewal.smul_mul,Renewal.mul_smul,
    map_smul,smul_eq_mul,read_split h]
  rfl

theorem weighted_stop (h : Stops n u) (r : ℝ) : Stops n (coord r u) := by
  intro w hw
  simp [coord,h w hw]

end
end Theory.KitaevCut.Renewal.Ends
