import Kitaev.Modulus
import Kitaev.PeriodicDoublet

/-!
# Inverting the periodic charge in the physical window
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevPauli.Ring.InverseCone
open KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ α β δ η ε L : ℝ} {l : ℕ}

abbrev Vec (n : ℕ) := Bits (n+3) → ℂ

variable {u v : Vec n}

/-- Odd occupation with nonnegative amplitudes after the alternating gauge. -/
def InCone (u : Vec n) : Prop := ∃ v : Vec n, u = SignRule.modulus negative gauge v

/-- The inverse charge is applied to the linear Majorana sum. -/
def response (β : ℝ) (u : Vec n) : Vec n :=
  (charge (n+3) β)⁻¹ *ᵥ (bsum (n+3) *ᵥ u)

def form (β : ℝ) (u : Vec n) : ℝ := (star u ⬝ᵥ response β u).re

theorem size_nonneg (u : Vec n) : 0 ≤ nsq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem size_pos (hu : u ≠ 0) : 0 < nsq u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

theorem energy_bound (β : ℝ) (u : Vec n) :
    2 * ringE β n * nsq u ≤ nsq (charge (n+3) β *ᵥ u) := by
  have h := (ring_bottom β n).1.dotProduct_mulVec_nonneg u
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, nsq_star,
    energy, smul_mulVec, dotProduct_smul, nsq_mulVec (charge_herm (by omega) _),
    smul_eq_mul, smul_eq_mul] at h
  have h' : (0:ℝ) ≤ 1/2 * nsq (charge (n+3) β *ᵥ u) - ringE β n * nsq u := by
    simpa using (Complex.le_def.mp h).1
  linarith only [h']

theorem invertible_charge (hβ : β ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    IsUnit (charge (n+3) β) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y h
  by_contra ne
  have p := size_pos (sub_ne_zero.mpr ne)
  have r := energy_bound β (x-y)
  rw [mulVec_sub,h,sub_self] at r
  have e := energy_pos (by omega) hβ (ring_ground β n)
  have f := lt_of_lt_of_le (mul_pos (mul_pos zero_lt_two e) p) r
  simp [nsq] at f

theorem response_eq (hβ : β ∈ Ioo (0:ℝ) (1/2)) (u : Vec n) :
    charge (n+3) β *ᵥ response β u = bsum (n+3) *ᵥ u := by
  rw [response,mulVec_mulVec,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
    (invertible_charge hβ n)),one_mulVec]

theorem ground_vector (hα : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    ∃ u : Vec n, InCone u ∧ 0 < nsq u ∧
      nsq (charge (n+3) α *ᵥ u) = 2 * ringE α n * nsq u := by
  let i : Bits (n+3) := flip 0 (fun _ => 1)
  have hi : negative i := by rw [negative,show i = flip 0 (fun _ => 1) from rfl,
    parity_flip,parity_vacuum]
  obtain ⟨v,hv,hvi⟩ := exists_at (by omega) hα (ring_ground α n) hi
  let u : Vec n := SignRule.modulus negative gauge v
  have hu : u ∈ eigenspace (n+3) α (ringE α n) := mem_iff.mpr
    ((ringRule (Ioo_subset_Ioc_self hα) (by omega) _).modulus_kernel
      (ring_ground α n).1 (mem_iff.mp hv))
  refine ⟨u,⟨v,rfl⟩,size_pos ?_,?_⟩
  · intro hz
    have e := congrFun hz i
    simp only [u,SignRule.modulus,ite_eq_left hi,Pi.zero_apply,Complex.ofReal_eq_zero,
      mul_eq_zero,norm_eq_zero] at e
    rcases e with f|f
    · have := gauge_sq i
      rw [f] at this
      norm_num at this
    exact hvi f
  · have e := congrArg (fun z => star u ⬝ᵥ z) (charge_square hu)
    rw [mulVec_mulVec,nsq_mulVec (charge_herm (by omega) _),dotProduct_smul,
      nsq_star,smul_eq_mul] at e
    exact_mod_cast e

end
end Theory.KitaevPauli.Ring.InverseCone
