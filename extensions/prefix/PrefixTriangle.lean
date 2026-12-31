import PrefixCommute

/-!
# A nonnegative squared norm for the joint event
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Prefix
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {A B C : Mat n} {u : Vec n}

theorem same_dot (hA : Aᵀ = A) (sA : A*A = 1) (v w : Vec n) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ w) = v ⬝ᵥ w := by
  rw [← symm_dot hA,mulVec_mulVec,sA,one_mulVec]

theorem swap_vec (h : A * B = B * A) (v : Vec n) :
    A *ᵥ (B *ᵥ v) = B *ᵥ (A *ᵥ v) := by rw [mulVec_mulVec,mulVec_mulVec,h]

theorem dot_four {x y z w : Vec n} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hz : z ⬝ᵥ z = 1) (hw : w ⬝ᵥ w = 1) (h1 : x ⬝ᵥ w = y ⬝ᵥ z)
    (h2 : y ⬝ᵥ w = x ⬝ᵥ z) (h3 : z ⬝ᵥ w = x ⬝ᵥ y) :
    1 - x ⬝ᵥ y - x ⬝ᵥ z + y ⬝ᵥ z ≥ 0 := by
  have h := dot_self_nonneg (x-y-z+w)
  simp only [sub_dotProduct,add_dotProduct,dotProduct_add,dotProduct_sub] at h
  rw [dotProduct_comm y x,dotProduct_comm z x,dotProduct_comm z y,
    dotProduct_comm w x,dotProduct_comm w y,dotProduct_comm w z] at h
  linarith only [hx,hy,hz,hw,h1,h2,h3,h]

theorem triangle (h : u ⬝ᵥ u = 1) (hA : Aᵀ = A) (hB : Bᵀ = B) (hC : Cᵀ = C)
    (sA : A*A = 1) (sB : B*B = 1) (sC : C*C = 1)
    (ab : A*B = B*A) (ac : A*C = C*A) (bc : B*C = C*B) :
    1 - (A *ᵥ u) ⬝ᵥ (B *ᵥ u) - (A *ᵥ u) ⬝ᵥ (C *ᵥ u) +
       (B *ᵥ u) ⬝ᵥ (C *ᵥ u) ≥ 0 := by
  apply dot_four (w := A *ᵥ (B *ᵥ (C *ᵥ u))) <;>
    try simp only [same_dot hA sA,same_dot hB sB,same_dot hC sC,h]
  · rw [symm_dot hB]
  · rw [swap_vec ab,same_dot hB sB,symm_dot hA]
  · rw [swap_vec bc,swap_vec ac,same_dot hC sC,symm_dot hA]

end
end Theory.KitaevCut.Prefix
