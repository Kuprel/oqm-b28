import RelativeTest

/-!
# A sufficient inequality on a cone of finite vectors

The two inequalities defining the cone involve only the charge and
the positive orthant. The certificate below is linear in its three
unknown matrices, with no ground vector among the data.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Relative
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {a b r s t c d p K x y z k : ℝ}

def cone (t : ℝ) (n : ℕ) : Set (Cube n → ℝ) :=
  {u | 0 ≤ u ∧ 0 ≤ arm t n *ᵥ u}

def tilt (t K : ℝ) (n : ℕ) := direction n + K • arm t n

theorem mem_cone (ht : 0 < t) {u : Cube n → ℝ} (hu : Good (arm t n) u s) :
    u ∈ cone t n := by
  refine ⟨hu.nonneg,?_⟩
  rw [hu.eig]
  exact fun i => mul_nonneg (ht.le.trans (signed_lower ht hu)) (hu.nonneg i)

theorem tilt_good {u : Cube n → ℝ} (hu : Good (arm t n) u s) (K : ℝ) :
    u ⬝ᵥ (tilt t K n *ᵥ u) = u ⬝ᵥ (direction n *ᵥ u) + K*s := by
  rw [tilt,add_mulVec,smul_mulVec,hu.eig,dotProduct_add,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,hu.unit,mul_one]

theorem single_of_cone
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hK : 0 ≤ K)
    (h : ∀ t : ℚ, 0 < (t:ℝ) → ∀ N : ℕ, ∃ n ≥ N,
      firstRoot n < t → (t:ℝ) < lastRoot n → ∀ u ∈ cone t n,
        u ⬝ᵥ u = 1 → Band n K (u ⬝ᵥ (arm t n *ᵥ u)) → 0 ≤ u ⬝ᵥ (tilt t K n *ᵥ u)) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply (single_iff_condition hp hK).mpr
  intro t ht N
  obtain ⟨n,hn,hj⟩ := h t ht N
  refine ⟨n,hn,fun hf hl u s hu hs => ?_⟩
  have eq : u ⬝ᵥ (arm t n *ᵥ u) = s := by
    rw [hu.eig,dotProduct_smul,smul_eq_mul,hu.unit,mul_one]
  have a := hj hf hl u (mem_cone ht hu) hu.unit (eq.symm ▸ hs)
  rw [tilt_good hu] at a
  linarith

def certificate (t K : ℝ) (n : ℕ) : Prop :=
  ∃ A B E : Mat n, (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 ≤ B i j) ∧
    (∀ i j, 0 ≤ E i j) ∧ ∀ i j,
      (arm t n * A + B * arm t n + arm t n * E * arm t n) i j ≤ tilt t K n i j

theorem vector_nonneg {A : Mat n} (hA : ∀ i j, 0 ≤ A i j)
    {u : Cube n → ℝ} (hu : 0 ≤ u) : 0 ≤ A *ᵥ u :=
  fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hu j)

theorem cone_dual (ht : 0 < t) {u v w : Cube n → ℝ} (hu : u ∈ cone t n)
    (hv : 0 ≤ v) (hw : arm t n *ᵥ v ≤ w) : 0 ≤ u ⬝ᵥ w := by
  apply le_trans _ (dotProduct_le_dotProduct_of_nonneg_left hw hu.1)
  rw [symm_dot (has_site ht n).choose_spec.dsym]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hu.2 i) (hv i)

theorem cone_bilinear (ht : 0 < t) (h : certificate t K n)
    {u v : Cube n → ℝ} (hu : u ∈ cone t n) (hv : v ∈ cone t n) :
    0 ≤ u ⬝ᵥ (tilt t K n *ᵥ v) := by
  obtain ⟨A,B,E,hA,hB,hE,hij⟩ := h
  apply cone_dual ht hu (add_nonneg (vector_nonneg hA hv.1) (vector_nonneg hE hv.2))
  have hle : (arm t n * A + B * arm t n + arm t n * E * arm t n) *ᵥ v ≤
      tilt t K n *ᵥ v :=
    fun i => dotProduct_le_dotProduct_of_nonneg_right (hij i) hv.1
  apply le_trans _ hle
  simp only [mulVec_add,add_mulVec,← mulVec_mulVec]
  exact add_le_add_left (le_add_of_nonneg_right (vector_nonneg hB hv.2)) _

theorem single_of_certificate
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hK : 0 ≤ K)
    (h : ∀ t : ℚ, 0 < (t:ℝ) → ∀ N : ℕ, ∃ n ≥ N,
      firstRoot n < t → (t:ℝ) < lastRoot n → certificate t K n) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_cone hp hK
  intro t ht N
  obtain ⟨n,hn,hj⟩ := h t ht N
  exact ⟨n,hn,fun hf hl _ hu _ _ => cone_bilinear ht (hj hf hl) hu hu⟩

end
end Theory.KitaevCut.Relative
