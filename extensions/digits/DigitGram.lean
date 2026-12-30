import DigitSign

/-!
# A column of packed integers suffices for all pairings
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products.Rays
open _root_.Theory.KitaevCut.Products Matrix Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

def unpackRays (U : Cube n → ℕ) (i : Fin m) : Vec n := fun j => field (U j) i

def joinRays (m : ℕ) (U : Cube n → ℕ) : Vec n :=
  fun j => (U j : ℤ) - broadcast m (2^50)

theorem unpack_short {U : Cube n → ℕ} (hu : every n (fun j => checkSmall m (U j)) = true) :
    ∀ i : Fin m, Short (unpackRays U i) :=
  fun i j => field_short ((every_true _).mp hu j) i

theorem join_eq {U : Cube n → ℕ} (hu : every n (fun j => checkSmall m (U j)) = true) :
    joinRays m U = ∑ i : Fin m, (2:ℤ)^(128*i.val) • unpackRays U i := by
  funext j
  rw [joinRays,field_eq ((every_true _).mp hu j),Finset.sum_apply]
  rfl

theorem gram_eq {U : Cube n → ℕ} (hu : every n (fun j => checkSmall m (U j)) = true)
    {G : IMat n} {d : Vec n} (hd : equal d (action G (joinRays m U)) = true) (v : Vec n) :
    inner v d = collect (m := m) (fun j => v ⬝ᵥ (G *ᵥ unpackRays U j)) := by
  rw [equal_true,action_eq,join_eq hu] at hd
  rw [inner_eq,hd,Matrix.mulVec_sum,dotProduct_sum]
  simp only [collect,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]

theorem gram_true (h : Fintype.card (Cube n) ≤ 32) {U : Cube n → ℕ}
    (hu : every n (fun j => checkSmall m (U j)) = true)
    {G : IMat n} {d : Vec n} (hg : smallMat G = true)
    (hd : equal d (action G (joinRays m U)) = true)
    (i : Fin m) (hs : checkSigns m (inner (unpackRays U i) d) = true) :
    ∀ j : Fin m, 0 ≤ unpackRays U i ⬝ᵥ (G *ᵥ unpackRays U j) := by
  rw [gram_eq hu hd] at hs
  apply checkSigns_true _ _ hs
  exact fun j => pair_bound h hg (unpack_short hu i) (unpack_short hu j)

end
end Theory.KitaevCut.Products.Rays
