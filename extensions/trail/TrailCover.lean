import TrailComplement

/-!
# A short positive sum dominates every interior vector
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Trail
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Hit Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def ticket (α : ℝ) (n : ℕ) := Real.sqrt ((cost α / 6)^(n+3))

theorem ticket_pos (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) : 0 < ticket α n :=
  Real.sqrt_pos_of_pos (pow_pos (div_pos (cost_mem ha).1 (by norm_num)) _)

theorem fare (ha : α ∈ Ioo (0:ℝ) (1/2)) (u : Config n) :
    ticket α n ≤ amount α n (n+3) u :=
  (Real.sqrt_le_iff.mpr ⟨amount_nn ha _ _ _,price_squared ha u⟩)

theorem component (ha : α ∈ Ioo (0:ℝ) (1/2)) (u : Config n) (m : ℕ) :
    inside α n m u ≤ Real.sqrt (law α n (2*m)) := by
  have hm := ha.2
  have hl := ha.1
  have hh : (2*α)^2 ≤ 1 := by nlinarith
  have h1 := mul_le_of_le_one_left (law_nn ha n (m+m)) hh
  rw [law_pair ha] at h1
  rw [Real.le_sqrt (inside_nn ha n m u) (law_nn ha n _),two_mul,sq]
  exact le_trans (Finset.single_le_sum (f := fun i => inside α n m i * inside α n m i)
    (fun i _ => mul_self_nonneg _) (Finset.mem_univ u)) h1

theorem cover (ha : α ∈ Ioo (0:ℝ) (1/2)) (n m : ℕ) :
    ticket α n • inside α n m ≤ Real.sqrt (law α n (2*m)) •
      ∑ i ∈ Finset.range (n+3), inside α n i := by
  rw [← first_sum]
  intro u
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm (Real.sqrt _)]
  rcases single_cases u with ⟨i,rfl⟩|hx
  · simp [inside,mask_point]
  have he := fare ha u
  rw [amount,Pi.add_apply,hx,zero_add] at he
  exact mul_le_mul he (component ha _ m) (inside_nn ha n m u) ((ticket_pos ha n).le.trans he)

theorem short_sum (ha : α ∈ Ioo (0:ℝ) (1/2)) (n j : ℕ) :
    (∑ i ∈ Finset.range (n+3), inside α n i) ⬝ᵥ inside α n j =
      (2*α)^2 * ∑ i ∈ Finset.range (n+3), law α n (i+j) := by
  rw [Finset.mul_sum]
  simp only [law_pair ha,sum_dotProduct]

theorem at_cut (ha : α ∈ Ioo (0:ℝ) (1/2)) (n m j : ℕ) :
    ticket α n * law α n (m+j) ≤ Real.sqrt (law α n (2*m)) *
      ∑ i ∈ Finset.range (n+3), law α n (i+j) := by
  have := ha.1
  have hh := cover ha n m
  have ht := dotProduct_le_dotProduct_of_nonneg_right hh (inside_nn ha n j)
  rw [smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    ← law_pair ha,short_sum ha] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*α)^2)
  rwa [mul_left_comm,mul_left_comm _ (Real.sqrt _)]

end
end Theory.KitaevPauli.Ring.Trail
