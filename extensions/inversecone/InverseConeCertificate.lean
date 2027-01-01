import InverseConeTest

/-!
# Finite matrix certificates using positive semidefinite matrices
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.InverseCone
open KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

variable {u : Vec n} {R : Register (n+3)}

def matrix (n : ℕ) (β : ℝ) : Register (n+3) :=
  (charge (n+3) β)⁻¹ * bsum (n+3)

def batch (n m j k : ℕ) : Register (n+3) :=
  ∑ i ∈ Finset.range k, ((1/(m:ℝ):ℝ) : ℂ) • matrix n (point m j i)

def eval (R : Register (n+3)) (u : Vec n) : ℝ := (star u ⬝ᵥ R *ᵥ u).re

/-- Allow a positive semidefinite part and an entrywise nonnegative
remainder in the odd sector after the alternating gauge. Doubling
avoids a division by two when taking the Hermitian part. -/
def Certificate (R : Register (n+3)) (K : ℝ) : Prop :=
  ∃ P : Register (n+3), P.PosSemidef ∧
    ∀ x y, negative x → negative y →
      0 ≤ gauge x * gauge y * ((R + Rᴴ + ((2*K:ℝ):ℂ) • 1 - P) x y).re

theorem eval_matrix (β : ℝ) (u : Vec n) :
    eval (matrix n β) u = form β u := by
  rw [eval,matrix,← mulVec_mulVec]
  rfl

theorem eval_batch (m j k : ℕ) (u : Vec n) :
    eval (batch n m j k) u = blockForm m j k u := by
  rw [eval,batch,sum_mulVec,dotProduct_sum,Complex.re_sum,blockForm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,← eval_matrix,eval]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem entry_bound (hu : InCone u) (h : ∀ x y, negative x → negative y →
    0 ≤ gauge x * gauge y * (R x y).re) : 0 ≤ eval R u := by
  obtain ⟨v,rfl⟩ := hu
  simp only [eval,mulVec,dotProduct,Finset.mul_sum,Complex.re_sum,Pi.star_apply]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  by_cases hx : negative x
  · by_cases hy : negative y
    · have e := mul_nonneg (h x y hx hy)
        (mul_nonneg (norm_nonneg (v x)) (norm_nonneg (v y)))
      simp only [SignRule.modulus,ite_eq_left hx,ite_eq_left hy,
        Complex.star_def,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
      linarith only [e]
    simp [SignRule.modulus,hy]
  simp [SignRule.modulus,hx]

theorem eval_adjoint (R : Register (n+3)) (u : Vec n) :
    eval Rᴴ u = eval R u := by
  rw [eval,eval,star_dotProduct u (Rᴴ *ᵥ u),star_mulVec,
    ← dotProduct_mulVec,conjTranspose_conjTranspose]
  simp

theorem Certificate.bound (h : Certificate R K) (hu : InCone u) :
    -K * nsq u ≤ eval R u := by
  obtain ⟨P,hP,h⟩ := h
  have w := entry_bound hu h
  have z := (Complex.le_def.mp (hP.dotProduct_mulVec_nonneg u)).1
  have y := eval_adjoint R u
  unfold eval at *
  rw [sub_mulVec,add_mulVec,add_mulVec,smul_mulVec,one_mulVec,
    dotProduct_sub,dotProduct_add,dotProduct_add,dotProduct_smul,nsq_star,smul_eq_mul,
    ← Complex.ofReal_mul,Complex.sub_re,Complex.add_re,Complex.add_re,
    Complex.ofReal_re] at w
  rw [Complex.zero_re] at z
  linarith only [w,z,y]

theorem lower_of_certificate (h : Certificate (matrix n β) K) : Lower β K n := by
  intro u hu
  rw [← eval_matrix]
  exact h.bound hu

theorem single_of_batches (hp : FirstZero p)
    (hc : 0 < c) (hcp : c < p) (hk : 0 < k) (hK : K ≤ c * harmonicSum k)
    (h : ∀ l : ℕ, ∃ m ≥ l, ∀ j : ℕ, segment p m j k →
      ∀ r : ℕ, ∃ n ≥ r, Certificate (batch n m j k) K) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_grid hp hc hcp hk hK
  intro l
  obtain ⟨m,hm,hg⟩ := h l
  refine ⟨m,hm,?_⟩
  intro j hj r
  obtain ⟨n,hn,he⟩ := hg j hj r
  refine ⟨n,hn,fun u hu => ?_⟩
  rw [← eval_batch]
  exact he.bound hu

end
end Theory.KitaevPauli.Ring.InverseCone
