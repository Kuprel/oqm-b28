import ReachCrossing

/-!
# A uniform bound on seeing a prescribed set bit in a pinned walk
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Reach
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x y u v : Vec n}

theorem walk_symm (ht : 0 < t) (n : ℕ) : (walk n t)ᵀ = walk n t := by
  rw [walk,transpose_add,transpose_one,layer_symm ht n]

theorem steps_ground (ht : 0 < t) (hu : Good (D t n) u 0) (k : ℕ) :
    steps t n k ⬝ᵥ u = scale n t ^ k * u (vac n) := by
  induction k with
  | zero => rw [steps,pow_zero,one_mulVec,PinRow.empty,single_dotProduct,one_mul,pow_zero,one_mul]
  | succ k ih =>
    rw [step_succ,← symm_dot (walk_symm ht n),mode ht hu,dotProduct_smul,smul_eq_mul,ih,pow_succ]
    ring

theorem dot_le_of_point (h : x ≤ y) (hv : 0 ≤ v) : x ⬝ᵥ v ≤ y ⬝ᵥ v :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h i) (hv i))

theorem test_pair (hv : Fourier v) (h : Under x u) (i : ℕ) :
    pair i v ⬝ᵥ x ≤ v ⬝ᵥ u := by
  have hs (n : ℕ) (i : ℕ) (v x : Vec n) : pair i v ⬝ᵥ x = v ⬝ᵥ pair i x := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      cases i with
      | zero =>
        have hs : (J (n+1))ᵀ = J (n+1) := by
          have e (X : Mat n) (hX : Xᵀ = X) :
              let E := (fromBlocks 0 X X 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)
              Eᵀ = E := by
            dsimp only
            rw [fromBlocks_transpose,transpose_zero,hX]
          exact e _ (site zero_lt_one _).tsym
        rw [pair0,pair0,symm_dot hs]
      | succ i =>
        rw [halves_dot,halves_dot v,(pair_succ ..).1,(pair_succ ..).2,
          (pair_succ ..).1,(pair_succ ..).2,ih,ih]
  rw [hs]
  exact (h.pair i).test hv

theorem test_fare (hv : Cone v) (hu : Cone u) (h : Under x u) (i : ℕ) :
    fare v i ⬝ᵥ x ≤ 2*(v ⬝ᵥ u) := by
  cases i with
  | zero =>
    have e := test_pair hv.2 h 0
    have a := hv.2.dot hu.2
    rw [fare]
    linarith only [e,a]
  | succ i =>
    rw [fare,add_dotProduct,two_mul]
    exact add_le_add (test_pair hv.2 h _) (test_pair hv.2 h _)

theorem choose_empty (i n : ℕ) : selectAt i (PinRow.empty n) = 0 := by
  funext a
  rw [selectAt,PinRow.empty,Pi.single_apply]
  by_cases h : a = vac n
  · simp [h,lamp_vac]
  · simp [h]

theorem exposure (ht : 0 < t) (hu : Good (D t n) u 0) (i k : ℕ) (hx : Under x u) :
    scale n t * (selectAt i (steps t n k) ⬝ᵥ x) ≤
      (8+4*t)*k*(steps t n k ⬝ᵥ u) := by
  induction k generalizing x with
  | zero =>
    rw [steps,pow_zero,one_mulVec,choose_empty,zero_dotProduct,Nat.cast_zero]
    ring_nf
    exact le_rfl
  | succ k ih =>
    have hp := scale_pos ht n
    have hv := steps_cone ht n k
    have ha := dot_le_of_point (walk_cost ht i hv.1) hx.1
    rw [add_dotProduct,← symm_dot (walk_symm ht n),smul_dotProduct,smul_eq_mul] at ha
    have hb := ih (hx.normalized ht hu)
    rw [dotProduct_smul,smul_eq_mul,mul_inv_cancel_left₀ hp.ne'] at hb
    have hc := test_fare hv (ground_cone ht hu) hx i
    rw [step_succ,← symm_dot (walk_symm ht n) _ u,mode ht hu,dotProduct_smul,smul_eq_mul,Nat.cast_succ]
    calc
      _ ≤ scale n t * ((8+4*t)*k*(steps t n k ⬝ᵥ u) + (4+2*t)*(2*(steps t n k ⬝ᵥ u))) :=
        mul_le_mul_of_nonneg_left (ha.trans
          (add_le_add hb (mul_le_mul_of_nonneg_left hc (by positivity)))) hp.le
      _ = _ := by ring

end
end Theory.KitaevCut.Reach
