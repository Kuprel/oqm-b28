import SusceptibilityDerivative

/-!
# The first-bond slope and the quadratic energy coefficient

Both limits equal the scalar obtained by solving the same linear system.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Susceptibility
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

theorem bond_eq (ht : 0 < t) (r : ℝ) (n : ℕ) :
    bond t r (n+1) = 2 * ((T (n+1) *ᵥ first t r n) ⬝ᵥ second t r n) := by
  rw [bond,J]
  erw [fromBlocks_mulVec,dot_sum]
  simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,zero_mulVec,zero_add,add_zero]
  change first t r n ⬝ᵥ (T (n+1) *ᵥ second t r n) + second t r n ⬝ᵥ
    (T (n+1) *ᵥ first t r n) = _
  rw [symm_dot (endpoint ht n).tsym,dotProduct_comm (second t r n),two_mul]

theorem bond_slope (ht : 0 < t) (n : ℕ) :
    Tendsto (fun r => bond t r (n+1) / r) (𝓝[>] (0:ℝ)) (𝓝 (1 - loss t n)) := by
  rw [loss,sub_sub_cancel]
  refine ((tendsto_const_nhds (x := (2:ℝ))).mul (dot_limit
    (mulVec_limit (tendsto_const_nhds (x := T (n+1))) (first_limit ht n))
    (second_derivative ht n))).congr' ?_
  exact Eventually.of_forall fun r => by
    dsimp only
    rw [bond_eq ht,dotProduct_smul,smul_eq_mul]; ring

theorem deficit_slope (ht : 0 < t) (n : ℕ) :
    Tendsto (fun r => deficit t r (n+1) / r) (𝓝[>] (0:ℝ)) (𝓝 (loss t n)) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (bond_slope ht n)
  rw [sub_sub_cancel] at h
  refine h.congr' ?_
  filter_upwards [right_side] with r hr
  rw [deficit,sub_div,div_self hr.ne']

theorem projected (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    (inserted t r (n+1) - total t (n+1)) * (u t n ⬝ᵥ first t r n) =
      r^2 * (u t n ⬝ᵥ first t r n) - 2*r * (source t n ⬝ᵥ second t r n) := by
  have a := partL_sq (r := r) ht (state t r (n+1))
  rw [(state_good ht hr.le _).sq] at a
  change inserted t r (n+1) • first t r n =
    (arm t (n+1) * arm t (n+1)) *ᵥ first t r n +
      r^2 • first t r n - (2*r) • (T (n+1) *ᵥ second t r n) at a
  have b := congrArg (fun w => u t n ⬝ᵥ w) a
  have hs := endpoint ht n
  rw [dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    symm_dot (show (arm t (n+1) * arm t (n+1))ᵀ = arm t (n+1) * arm t (n+1) by rw [transpose_mul,hs.dsym]),
    (ground ht n).sq,smul_dotProduct,symm_dot hs.tsym] at b
  simp only [smul_eq_mul] at b
  rw [← value_sq ht,source]
  linarith only [b]

theorem gain_slope (ht : 0 < t) (n : ℕ) :
    Tendsto (fun r => (inserted t r (n+1) - total t (n+1))/r^2)
      (𝓝[>] (0:ℝ)) (𝓝 (loss t n)) := by
  have a := dot_limit (tendsto_const_nhds (x := u t n)) (first_limit ht n)
  rw [(ground ht n).unit] at a
  have b := dot_limit (tendsto_const_nhds (x := source t n)) (second_derivative ht n)
  have c := (a.sub ((tendsto_const_nhds (x := (2:ℝ))).mul b)).div a one_ne_zero
  rw [div_one] at c
  refine c.congr' ?_
  filter_upwards [right_side,a.eventually (Ioi_mem_nhds zero_lt_one)] with r hr hh
  have h : 0 < u t n ⬝ᵥ first t r n := hh
  dsimp only [Pi.div_apply]
  rw [dotProduct_smul,smul_eq_mul]
  field_simp
  linarith only [projected ht hr n]

end
end Theory.KitaevCut.Susceptibility
