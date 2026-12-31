import ExcursionRatio
import WalkInteger

/-!
# Integer polynomial walks

Every entry is constructed over the integers. The parameter of the
ordinary and reversed blocks is the same indeterminate.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Excursions
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary Susceptibility
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

open InverseMoment

def pairFlip (n : ℕ) : PMat (n+1) :=
  (fromBlocks 0 (InverseMoment.flip n) (InverseMoment.flip n) 0 :
    Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) (Polynomial ℤ))

def up (n : ℕ) : PMat (n+1) :=
  Walk.shift (n+1) + (8+4*Polynomial.X : Polynomial ℤ) • (1 : PMat (n+1))

def down (n : ℕ) : PMat (n+1) :=
  Walk.shift (n+1) + (4 : Polynomial ℤ) • (1 + pairFlip n)

noncomputable def paths (n : ℕ) : ℕ → Walk.PV (n+1)
  | 0 => Walk.origin (n+1)
  | i+1 => up n *ᵥ paths n i

noncomputable def jumps (n : ℕ) : ℕ → Walk.PV (n+1)
  | 0 => 0
  | i+1 => down n *ᵥ jumps n i +
      (2 : Polynomial ℤ) • (InverseMoment.flip (n+1) *ᵥ paths n i)

def top (n i : ℕ) : Polynomial ℤ :=
  2 * ((InverseMoment.flip (n+1) *ᵥ paths n i) ⬝ᵥ jumps n i)

def bottom (n i : ℕ) : Polynomial ℤ := paths n i ⬝ᵥ paths n i

theorem eval_pairFlip (t : ℝ) (n : ℕ) :
    (evaluate t).mapMatrix (pairFlip n) = J (n+1) := by
  rw [pairFlip,J,← eval_flip t]
  erw [RingHom.mapMatrix_apply,fromBlocks_map]
  ext (i|i) (j|j) <;> simp [RingHom.mapMatrix_apply]

theorem eval_scaled (t : ℝ) (A : PMat n) (q : Polynomial ℤ) :
    (evaluate t).mapMatrix (q • A) = (evaluate t q) • (evaluate t).mapMatrix A := by
  ext i j
  simp [RingHom.mapMatrix_apply]

theorem eval_up (t : ℝ) (n : ℕ) : (evaluate t).mapMatrix (up n) = upper t n := by
  rw [up,map_add,Walk.eval_shift,eval_scaled,map_one,map_add,map_mul,map_ofNat,
    map_ofNat,eval_X,upper]

theorem eval_down (t : ℝ) (n : ℕ) : (evaluate t).mapMatrix (down n) = lower t n := by
  rw [down,map_add,Walk.eval_shift,eval_scaled,map_add,map_one,eval_pairFlip,map_ofNat,lower]

theorem eval_paths (t : ℝ) (n i : ℕ) : evaluate t ∘ paths n i = plain t n i := by
  induction i with
  | zero => exact Walk.eval_origin t (n+1)
  | succ i ih => rw [paths.eq_2,Walk.eval_action,eval_up,ih,plain.eq_2]

theorem eval_jumps (t : ℝ) (n i : ℕ) : evaluate t ∘ jumps n i = marked t n i := by
  induction i with
  | zero => ext; simp [jumps,marked]
  | succ i ih =>
    have h (x y : Walk.PV (n+1)) : evaluate t ∘ (x + (2 : Polynomial ℤ) • y) =
        (evaluate t ∘ x) + (2:ℝ) • (evaluate t ∘ y) := by
      ext j
      simp [map_ofNat]
    rw [jumps.eq_2,h,Walk.eval_action,Walk.eval_action,eval_down,eval_flip,ih,eval_paths,
      marked.eq_2]

theorem eval_top (t : ℝ) (n i : ℕ) : evaluate t (top n i) = numerator t n i := by
  rw [top,map_mul,map_ofNat,RingHom.map_dotProduct,Walk.eval_action,eval_flip,
    eval_paths,eval_jumps,numerator]

theorem eval_bottom (t : ℝ) (n i : ℕ) :
    evaluate t (bottom n i) = denominator t n i := by
  rw [bottom,RingHom.map_dotProduct,eval_paths,denominator]

end
end Theory.KitaevCut.Excursions
