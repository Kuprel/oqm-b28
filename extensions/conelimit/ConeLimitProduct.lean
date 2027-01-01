import ConeSquareBound

/-!
# A positive product amplitude in every rotation grouping
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Theory.KitaevPauli.Ring.ConeLimit
open InverseCone ConeWeights ConeSquare KitaevCut UnsolvedTargets
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}

def value (x : Fin 2) : ℝ := if x = 0 then 1 else 2
def factor (x : Fin 2) : ℝ := if x = 0 then 2 else 1/2
def amp (x : Bits N) : ℝ := ∏ i, value (x i)
def weight (x : Bits N) : ℝ := amp x ^ 2

def trial (N : ℕ) : Bits N → ℂ :=
  fun x => if negative x then ↑(gauge x * amp x) else 0

theorem amp_pos (x : Bits N) : 0 < amp x := by
  refine Finset.prod_pos fun i _ => ?_
  unfold value
  split <;> norm_num

theorem weight_pos (x : Bits N) : 0 < weight x := sq_pos_of_pos (amp_pos x)

theorem amp_flip (i : Fin N) (x : Bits N) :
    amp (flip i x) = factor (x i) * amp x := by
  have h (j : Fin N) : value (flip i x j) =
      (if i = j then factor (x j) else 1) * value (x j) := by
    by_cases hj : i = j
    · subst j
      rw [flip_same,ite_eq_left rfl]
      generalize x i = v
      fin_cases v <;> norm_num [factor,value]
    rw [flip_other (Ne.symm hj),ite_eq_right hj,one_mul]
  unfold amp
  simp_rw [h]
  rw [Finset.prod_mul_distrib,Fintype.prod_ite_eq]

theorem weight_flip (i : Fin N) (x : Bits N) :
    weight (flip i x) = factor (x i)^2 * weight x := by
  rw [weight,weight,amp_flip,mul_pow]

theorem norm_trial (x : Bits N) :
    ‖trial N x‖^2 = if negative x then weight x else 0 := by
  unfold trial
  split
  · rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,pow_two (gauge x),gauge_sq,one_mul]
    rfl
  simp

theorem trial_pos (N : ℕ) [NeZero N] : 0 < nsq (trial N) := by
  let x : Bits N := flip 0 (fun _ => 1)
  have hx : negative x := by unfold x negative;rw [parity_flip,parity_vacuum]
  refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x,Finset.mem_univ _,?_⟩
  rw [norm_trial,ite_eq_left hx]
  exact weight_pos _

theorem trial_lift {ι : Type} {label : Bits (n+3) → ι} (h : Covers label) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ trial (n+3) = lift label v := by
  obtain ⟨rep,hr⟩ := h
  refine ⟨fun i => amp (rep i),fun i => (amp_pos _).le,?_⟩
  funext x
  by_cases hx : negative x
  · obtain ⟨k,hk⟩ := hr x hx
    have ha : amp (rep (label x)) = amp x := by
      refine Fintype.prod_equiv (Equiv.addLeft (k : Fin (n+3))) _ _ (fun j => ?_)
      rw [hk]
      rfl
    simp only [trial,lift,ite_eq_left hx,ha]
  simp [trial,lift,hx]

end
end Theory.KitaevPauli.Ring.ConeLimit
