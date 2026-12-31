import ResetNorm

/-!
# Convergence along even powers by polarization
-/

set_option autoImplicit false
set_option maxHeartbeats 360000
namespace Theory.KitaevPauli.Ring.Reset
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

variable {u : Vec n} {P : Table n}

def sqStep (P : Table n) (v : Vec n) (k : ℕ) : ℝ :=
  (P^k *ᵥ v) ⬝ᵥ (P^k *ᵥ v)

def endSq (P : Table n) (v : Vec n) := ⨅ k, sqStep P v k

theorem tendsto_sqStep (hu : ∀ i, 0 < u i) (hp : ∀ i j, 0 ≤ P i j)
    (hs : Pᵀ = P) (he : P *ᵥ u = u) (v : Vec n) :
    Tendsto (sqStep P v) atTop (𝓝 (endSq P v)) := by
  apply tendsto_atTop_ciInf
  · apply antitone_nat_of_succ_le
    intro k
    have h := contract (c:=1) hu hp hs (by rw [one_smul];exact he) (P^k *ᵥ v)
    simpa only [sqStep,pow_succ',← mulVec_mulVec,one_pow,one_mul] using h
  · refine ⟨0,?_⟩
    rintro _ ⟨k,rfl⟩
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

def endVec (P : Table n) (v : Vec n) : Vec n := fun i =>
  (endSq P (Pi.single i 1 + v) - endSq P (Pi.single i 1) - endSq P v) / 2

theorem read_even (hs : Pᵀ = P) (v : Vec n) (i : Config n) (k : ℕ) :
    (P^(2*k) *ᵥ v) i =
      (sqStep P (Pi.single i 1 + v) k - sqStep P (Pi.single i 1) k - sqStep P v k) / 2 := by
  have hs' : (P^k)ᵀ = P^k := by rw [transpose_pow,hs]
  have hd : (P^k *ᵥ Pi.single i 1) ⬝ᵥ (P^k *ᵥ v) = (P^(2*k) *ᵥ v) i := by
    rw [dotProduct_comm,dot_symm hs',mulVec_mulVec,← pow_add,← two_mul,
      single_dotProduct,one_mul]
  unfold sqStep
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_comm (P^k *ᵥ v) (P^k *ᵥ Pi.single i 1),hd]
  ring

theorem tendsto_even (hu : ∀ i, 0 < u i) (hp : ∀ i j, 0 ≤ P i j)
    (hs : Pᵀ = P) (he : P *ᵥ u = u) (v : Vec n) :
    Tendsto (fun k : ℕ => P^(2*k) *ᵥ v) atTop (𝓝 (endVec P v)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simp_rw [read_even hs]
  have h := tendsto_sqStep hu hp hs he
  exact (((h (Pi.single i 1 + v)).sub (h (Pi.single i 1))).sub (h v)).div_const 2

theorem endVec_fixed (hu : ∀ i, 0 < u i) (hp : ∀ i j, 0 ≤ P i j)
    (hs : Pᵀ = P) (he : P *ᵥ u = u) (v : Vec n) :
    P *ᵥ (P *ᵥ endVec P v) = endVec P v := by
  have h := tendsto_even hu hp hs he v
  have hc : Continuous (fun x : Vec n => P *ᵥ (P *ᵥ x)) :=
    continuous_const.matrix_mulVec (continuous_const.matrix_mulVec continuous_id)
  apply tendsto_nhds_unique ((hc.tendsto _).comp h)
  apply Tendsto.congr' _ (h.comp (tendsto_add_atTop_nat 1))
  filter_upwards with k
  simp only [Function.comp_apply,mulVec_mulVec,show 2 * (k+1) = 2 + 2*k by omega,
    pow_add,pow_two]

end
end Theory.KitaevPauli.Ring.Reset
