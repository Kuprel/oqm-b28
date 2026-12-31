import PinRowTest

/-!
# Which side of zero the first pair detects
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Hinge
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n}

def signal (t : ℝ) (u : Vec n) := t*(u ⬝ᵥ u) - u ⬝ᵥ (J n *ᵥ u)

theorem signal_smul (t c : ℝ) (u : Vec n) : signal t (c • u) = c^2 * signal t u := by
  simp only [signal,smul_dotProduct,dotProduct_smul,mulVec_smul,smul_eq_mul]
  ring

theorem signal_continuous (n : ℕ) (t : ℝ) : Continuous (signal (n:=n) t) := by
  have h : Continuous (fun x : Vec n => J n *ᵥ x) :=
    continuous_const.matrix_mulVec continuous_id
  exact (continuous_const.mul (continuous_id.dotProduct continuous_id)).sub
    (continuous_id.dotProduct h)

theorem signal_eq (ht : 0 < t) (hu : Good (D t n) u s) :
    signal t u = s * (u ⬝ᵥ (T n *ᵥ u)) := by
  have e := congrArg (fun M => u ⬝ᵥ (M *ᵥ u)) (site ht n).anti
  simp only [add_mulVec,← mulVec_mulVec,dotProduct_add,smul_mulVec,sub_mulVec,
    one_mulVec,dotProduct_smul,dotProduct_sub,smul_eq_mul] at e
  rw [symm_dot (site ht n).dsym,hu.eig,smul_dotProduct,mulVec_smul,
    dotProduct_smul,smul_eq_mul] at e
  unfold signal
  linarith only [e]

theorem flipped_pos (ht : 0 < t) (hu : Good (D t n) u s) :
    0 < u ⬝ᵥ (T n *ᵥ u) := by
  have hp := hu.pos (site ht n).neg (site ht n).conn
  apply Finset.sum_pos _ univ_nonempty
  intro i _
  obtain ⟨j,hj⟩ := T_row (site ht n) i
  refine mul_pos (hp i) ?_
  exact Finset.sum_pos' (fun k _ => mul_nonneg ((site ht n).tpos i k) (hp k).le)
    ⟨j,mem_univ _,mul_pos (((site ht n).tpos i j).lt_of_ne hj.symm) (hp j)⟩

end
end Theory.KitaevCut.Hinge
