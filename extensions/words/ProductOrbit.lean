import ProductCone

/-!
# Passing a two-column comparison to the ground vectors
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products
open _root_.Theory.KitaevCut.Localization Filter Matrix Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A H T : Matrix ι ι ℝ} {u v w : ι → ℝ} {L : Set (ι → ℝ)}

def halfspaces (T : Matrix ι ι ℝ) (w : ι → ℝ) : Set (ι → ℝ) :=
  {v | ∀ m : ℕ, 0 ≤ (T^m *ᵥ v) ⬝ᵥ w}

theorem halfspaces_stable (T : Matrix ι ι ℝ) (w : ι → ℝ) :
    Stable T (halfspaces T w) where
  closed := by
    rw [halfspaces,Set.ofPred_forall]
    apply isClosed_iInter
    intro m
    exact isClosed_le continuous_const (by unfold mulVec dotProduct; fun_prop)
  add := by
    intro v z hv hz m
    rw [mulVec_add,add_dotProduct]
    exact add_nonneg (hv m) (hz m)
  scale := by
    intro v a ha hv m
    rw [mulVec_smul,smul_dotProduct,smul_eq_mul]
    exact mul_nonneg ha (hv m)
  step := by
    intro v hv m
    rw [mulVec_mulVec,← pow_succ]
    exact hv (m+1)

theorem from_column [Nonempty ι] (hs : Aᵀ = A) (hn : Neg (A*A)) (hc : Conn (A*A))
    (hg : Good A u s) (hw : w ⬝ᵥ w = 1) (hover : 0 < u ⬝ᵥ w) (d : ℝ)
    (h : ∀ m : ℕ, 0 ≤ ((d • 1 - A*A)^m *ᵥ w) ⬝ᵥ v) : 0 ≤ u ⬝ᵥ v := by
  have h' := ground hs hn hc hg (halfspaces_stable (d • 1 - A*A) v) h hw hover
  simpa only [pow_zero,one_mulVec] using h' 0

theorem from_columns [Nonempty ι] {B : Matrix ι ι ℝ}
    (ha : Aᵀ = A) (ha₁ : Neg (A*A)) (ha₂ : Conn (A*A))
    (hb : Bᵀ = B) (hb₁ : Neg (B*B)) (hb₂ : Conn (B*B))
    (hu : Good A u s) (hv : Good B v t) (hw : w ⬝ᵥ w = 1)
    (hx : 0 < u ⬝ᵥ w) (hy : 0 < v ⬝ᵥ w)
    (c d : ℝ) (ht : Tᵀ = T)
    (h : ∀ m k : ℕ, 0 ≤ ((c • 1 - A*A)^m *ᵥ w) ⬝ᵥ
      (T *ᵥ ((d • 1 - B*B)^k *ᵥ w))) : 0 ≤ u ⬝ᵥ (T *ᵥ v) := by
  apply from_column ha ha₁ ha₂ hu hw hx c
  intro m
  rw [symm_dot ht,dotProduct_comm]
  apply from_column hb hb₁ hb₂ hv hw hy d
  intro k
  rw [symm_dot ht,dotProduct_comm]
  exact h m k


end
end Theory.KitaevCut.Products
