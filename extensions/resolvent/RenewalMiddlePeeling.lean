import RenewalMiddleForm

/-!
# Matching a substitution against the middle

The second prefix can end past the first. Matches ending exactly at
the join already occur in the first order. For a closed middle this
leaves no disjoint term in the second order.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {u v f g : Series} {n : ℕ}

theorem peel_clip (hf : Stops n f) (p g : Series) :
    pair 1 (peel false p (clip true f)) g = p [] * pair 1 (clip true f) g := by
  have he : pair 1 (peel false p (clip true f)) g =
      pair 1 (clip true f) (p ⋆ᵣ g) := by
    rw [along_one ((hf.clip true).peeling _ _),along_one (hf.clip true),
      adjoint_left (hf.clip true)]
  rw [he,clip_root,clip_root]
  simp only [mul]
  ring

theorem trim_col {I : Type} [Fintype I] [DecidableEq I]
    (b : Basis I) (j : I) (x : I → ℝ) :
    build (b.response true j) x [] = x j := by
  simp [build,Finset.sum_apply,b.start,Matrix.one_apply]

theorem match_left (hv : Stops n v) (z : Bool) (p q k b e u : Series) :
    pair 1 (e ⋆ᵣ clip z (middleOf p q u) ⋆ᵣ b) (peel false k v) =
      segment z p q (k ⋆ᵣ e) b u v := by
  change pair 1 (inserted z p q e b u) _ = _
  rw [inserted_pair (hv.peeling _ _),segment,middle_peel hv,segment]

theorem match_right (hv : Stops n v) (z : Bool) (p q k b u : Series) :
    pair 1 (clip z (middleOf p q u) ⋆ᵣ b) (peel false k v) =
      segment z p q k b u v := by
  rw [← empty_mul (clip z _ ⋆ᵣ b),match_left hv,mul_empty]

def further (z : Bool) (p q k b c u v : Series) :=
  if z then 0 else segment false (p ⋆ᵣ c) q k b u v -
    c [] * segment false p q k b u v

theorem peel_further (hu : Stops n u) (z : Bool) (p q k b c v : Series) :
    pair 1 (peel false c (clip z (middleOf p q u))) (middleOf k b v) -
      c [] * segment z p q k b u v = further z p q k b c u v := by
  cases z
  · rw [clip_false,middle_extra hu]
    rfl
  · rw [peel_clip (hu.middleOf _ _),segment,sub_self]
    rfl

end
end Theory.KitaevCut.Renewal.Ends
