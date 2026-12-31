import Kitaev.PeriodicDoublet

/-!
# Total mass of all lengths of a nonnegative symmetric walk

A positive supersolution suffices for the upper bound. The lower
bound uses just one nonzero nonnegative eigenvector.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevPauli.Ring.Survival
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k : ℕ} {a b r s t c d p K x y z α β : ℝ}

variable {ι : Type} [Fintype ι] {P : Matrix ι ι ℝ}

def total (P : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, P i j

theorem mass_le {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hp : ∀ i j, 0 ≤ P i j)
    (hs : Pᵀ = P) (he : P *ᵥ r ≤ c • r) : total P ≤ Fintype.card ι * c := by
  let f := fun i j => P i j * r j / r i
  have hf : ∑ i, ∑ j, f i j ≤ Fintype.card ι * c := by
    calc
      _ ≤ ∑ _ : ι, c := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold f
        rw [← Finset.sum_div]
        exact (div_le_iff₀ (hr i)).mpr (he i)
      _ = _ := by simp
  have hpair (i j : ι) : 2 * P i j ≤ f i j + f j i := by
    have hsym : P j i = P i j := congrFun (congrFun hs i) j
    unfold f
    rw [hsym]
    have hi := hr i
    have hj := hr j
    field_simp
    nlinarith only [mul_nonneg (hp i j) (sq_nonneg (r i-r j))]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hpair i j
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun i j => f j i)] at h
  unfold total
  linarith only [hf,h]

theorem mass_ge {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hn : ∃ i, 0 < u i)
    (hp : ∀ i j, 0 ≤ P i j) (he : P *ᵥ u = c • u) : c ≤ total P := by
  have hv : 0 < ∑ i, u i := by
    obtain ⟨i,hi⟩ := hn
    exact Finset.sum_pos' (fun j _ => hu j) ⟨i,Finset.mem_univ i,hi⟩
  apply le_of_mul_le_mul_right _ hv
  unfold total
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  change (c • u) i ≤ _
  rw [← he, mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun k _ => hu k) (Finset.mem_univ j)) (hp i j)

variable [DecidableEq ι]

theorem entries_pow (hp : ∀ i j, 0 ≤ P i j) (k : ℕ) : ∀ i j, 0 ≤ (P^k) i j := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero,Matrix.one_apply]
    split <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hp l j)

theorem super_pow {r : ι → ℝ} (hc : 0 ≤ c) (hp : ∀ i j, 0 ≤ P i j)
    (he : P *ᵥ r ≤ c • r) (k : ℕ) : P^k *ᵥ r ≤ c^k • r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← mulVec_mulVec,pow_succ',mul_smul]
    apply le_trans (b := P^k *ᵥ (c • r))
    · intro i
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (he j) (entries_pow hp k i j)
    rw [mulVec_smul]
    exact fun i => mul_le_mul_of_nonneg_left (ih i) hc

theorem power_bounds {r u : ι → ℝ} (hr : ∀ i, 0 < r i) (hu : ∀ i, 0 ≤ u i)
    (hn : ∃ i, 0 < u i) (hc : 0 ≤ c) (hp : ∀ i j, 0 ≤ P i j) (hs : Pᵀ = P)
    (hr' : P *ᵥ r ≤ c • r) (hu' : P *ᵥ u = c • u) (k : ℕ) :
    c^k ≤ total (P^k) ∧ total (P^k) ≤ Fintype.card ι * c^k := by
  refine ⟨mass_ge hu hn (entries_pow hp k) ?_,
    mass_le hr (entries_pow hp k) (by rw [transpose_pow,hs]) (super_pow hc hp hr' k)⟩
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,← mulVec_mulVec,hu',mulVec_smul,ih,pow_succ',mul_smul]

end
end Theory.KitaevPauli.Ring.Survival
