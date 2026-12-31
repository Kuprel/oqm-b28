import HitRate

/-!
# A finite error bound for the optimal excursion rate
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

theorem constant_test (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    1-(1-2*α)^2 ≤ root α n := by
  obtain ⟨u,hu,he⟩ := step_eigen ha n
  have hm := probability_sum ha n 1
  have ht : pinned α n 0 = 1 := by rw [pinned,weight_empty,single_point]
  rw [series_inc,series_zero,ht,pow_zero,zero_add,mul_one,mul_one] at hm
  let v : Vec n := fun _ => 1
  have h := Endpoint.rayleigh hu (K_nn ha n) (K_symm α n)
    ((K_step α u).trans he) v
  have he' : v ⬝ᵥ (Kmat α n *ᵥ v) = mass α n 1 := by
    rw [K_step,step,dotProduct_smul,smul_eq_mul,mass,paths,pow_one,pow_one,div_eq_inv_mul]
    simp [Survival.total,dotProduct,mulVec,v]
  have hs : v ⬝ᵥ v = (2:ℝ)^(n+2) := by simp [v,dotProduct,states]
  rw [he',hs] at h
  rw [← show volume α n 1 = 1-(1-2*α)^2 by linarith only [hm]]
  exact (div_le_iff₀ (by positivity)).mpr h

theorem prod_bound (ha : α ∈ Ioo (0:ℝ) (1/2)) (hy : y ∈ Rates α n) (h : y < root α n) :
    (root α n - f α 1 n 1) * (root α n - y) ≤ (2*α)^2/((n+3:ℕ):ℝ) := by
  have hr := hy.1.trans_lt h
  have hb : 1 ≤ 1 / root α n := (le_div_iff₀ hr).2 (by simpa using root_le_one ha n)
  have hh : 1 / root α n * y < 1 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hr]
    simpa using h
  have hq := (critical ha hb (one_div_mul_cancel hr.ne')).comp (tendsto_add_atTop_nat 1)
  have ht := le_of_tendsto hq (Eventually.of_forall (f_geometric ha hy (zero_le_one.trans hb) hh))
  rw [show 1-1/root α n*y = (root α n-y) / root α n by field_simp] at ht
  have hp := sub_pos.mpr h
  field_simp at ht ⊢
  linarith only [ht]

def estimate (α : ℝ) (n : ℕ) := max (1-(1-2*α)^2) (rate α n)

theorem estimate_le (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) : estimate α n ≤ root α n :=
  max_le (constant_test ha n) (rate_le (root_mem ha n))

theorem estimate_bound (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    (root α n - estimate α n)^2 ≤ (2*α)^2/((n+3:ℕ):ℝ) := by
  rcases (rate_le (root_mem ha n)).eq_or_lt with he|hlt
  · have hv := le_antisymm (estimate_le ha n) (he.ge.trans (le_max_right _ _))
    rw [hv,sub_self]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity
  have hh := prod_bound ha (rate_mem ha n) hlt
  have hv : f α 1 n 1 ≤ estimate α n := by
    rw [one_step ha]
    exact (sub_le_self _ (by positivity)).trans (le_max_left _ _)
  rw [sq]
  exact le_trans (mul_le_mul (sub_le_sub_left hv _) (sub_le_sub_left (le_max_right _ _) _)
    (sub_nonneg.mpr (estimate_le ha n))
    (sub_nonneg.mpr (hv.trans (estimate_le ha n)))) hh

end
end Theory.KitaevPauli.Ring.Hit
