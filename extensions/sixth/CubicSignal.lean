import CubicMoment
import CubicHolder

/-!
# The loss cubed is bounded by the first-bond deficit times the energy
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Cubic
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Boundary Susceptibility Amplified
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem weighted {v f g : Cube n → ℝ} (hv : 0 ≤ v) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    (g ⬝ᵥ layer v f 1)^3 ≤ (g ⬝ᵥ v)*(g ⬝ᵥ g)*(layer v f 3 ⬝ᵥ v) := by
  refine triple (X := fun i => g i * v i) (Y := fun i => g i * g i)
    (Z := fun i => layer v f 3 i * v i) (W := fun i => g i * layer v f 1 i)
    (fun i => mul_nonneg (hg i) (hv i)) (fun i => mul_self_nonneg _)
    (fun i => mul_nonneg (mul_nonneg (hv i) (pow_nonneg (hf i) _)) (hv i))
    (fun i => mul_nonneg (hg i) (mul_nonneg (hv i) (pow_nonneg (hf i) _))) ?_
  intro i
  unfold layer
  ring

theorem overlap (ht : 1/8 ≤ t) (n : ℕ) :
    (source t n ⬝ᵥ potential t n)^3 ≤ (source t n ⬝ᵥ u t n)*(256/75) := by
  have p : 0 < t := by linarith
  have h := weighted (u_pos p n) (quotient_nonneg p n) (source_pos p n)
  rw [quotient_eq p,source_unit p,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (moment ht n)
    (dotProduct_nonneg_of_nonneg (source_pos p n) (u_pos p n)))

theorem finite (ht : 1/8 ≤ t) (n : ℕ) :
    loss t n ^ 3 ≤ (16384/75)*total t (n+1)*deficit t t n := by
  have p : 0 < t := by linarith
  have h := mul_le_mul_of_nonneg_left (overlap ht n) (pow_nonneg (value_pos p n).le 3)
  rw [loss_potential p,total_eq p (ground p n),← source_pair p]
  linarith only [h]

theorem below (ht : 1/8 ≤ t) (n : ℕ) (h : total t (n+1) ≤ 1/2) :
    (loss t n / 5)^3 ≤ deficit t t n := by
  have p : 0 < t := by linarith
  have a := mul_nonneg (value_pos p n).le
    (dotProduct_nonneg_of_nonneg (source_pos p n) (u_pos p n))
  rw [source_pair p] at a
  linarith only [finite ht n,mul_le_mul_of_nonneg_right h a,a]

theorem sixth (ht : 1/8 ≤ t) (n : ℕ) (h : total t (n+1) ≤ 1/2) :
    (loss t n / 5)^6 ≤ total t (n+1) - total t n := by
  have p : 0 < t := by linarith
  rw [show 6 = 3*2 by rfl,pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg (div_nonneg (loss_range p n).1 (by norm_num)) _)
    (below ht n h) 2).trans (deficit_sq p p.le le_rfl n)

end
end Theory.KitaevCut.Cubic
