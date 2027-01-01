import GreenLimitRows

/-!
# Commutation forced by a symmetric Green matrix
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenLimit
open KitaevCut UnsolvedTargets ConeLimit Single
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {u v w : Green.Vec n} {P G H : Green.Mat n}

theorem by_odd_dots (hu : Green.Supported u) (hv : Green.Supported v)
    (h : ∀ w : Green.Vec n, Green.Supported w → w ⬝ᵥ u = w ⬝ᵥ v) : u = v := by
  funext x
  by_cases hx : negative x
  · have hw : Green.Supported (Pi.single x (1:ℝ)) := by
      intro y hy
      exact Pi.single_eq_of_ne (show y ≠ x by rintro rfl;contradiction) _
    simpa using h _ hw
  rw [hu _ hx,hv _ hx]

theorem right_action (hp : Green.Source P) (hg : Green.Resolvent a P G) :
    Green.op a n *ᵥ keep (G *ᵥ v) = keep (P *ᵥ v) := by
  apply by_odd_dots (supports_op a (keep_ok _)) (keep_ok _)
  intro w hw
  rw [paired (op_symm a n),keep_dot (supports_op a hw),keep_dot hw,
    paired hg.symmetric,hg.left _ hw,paired hp.symmetric]

theorem intertwine (hp : Green.Source P) (hg : Green.Resolvent a P G)
    (hv : Green.Supported v) :
    Green.op a n *ᵥ keep (P *ᵥ v) = keep (P *ᵥ Green.op a n *ᵥ v) := by
  rw [← hg.left v hv,right_action hp hg]

def uniform (n : ℕ) : Green.Vec n := keep (fun _ => 1)

theorem uniform_ok (n : ℕ) : Green.Supported (uniform n) := keep_ok _

theorem uniform_apply {x : Green.Index n} (h : negative x) : uniform n x = 1 :=
  keep_apply _ h

theorem uniform_row (a : ℝ) {x : Green.Index n} (hx : negative x) :
    (Green.op a n *ᵥ uniform n) x =
    2/a^2 * ∑ i, ((1-2*a)^2/2 + a*(1-2*a) * z (x i)) := by
  rw [op_eq _ _ hx]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh : negative (pairFlip (i+1) x) := by rw [negative,parity_pair];exact hx
  rw [part,uniform_apply hx,uniform_apply hh]
  ring

theorem uniform_half (n : ℕ) : Green.op (1/2) n *ᵥ uniform n = 0 := by
  funext x
  by_cases hx : negative x
  · rw [uniform_row _ hx]
    norm_num
  exact supports_op _ (uniform_ok n) x hx

theorem source_kernel (hp : Green.Source P) (hg : Green.Resolvent (9/20) P G)
    (hh : Green.Resolvent (5/11) P H) :
    Green.op (1/2) n *ᵥ keep (P *ᵥ uniform n) = 0 := by
  funext x
  by_cases hx : negative x
  · rw [interpolate _ hx,intertwine hp hh (uniform_ok n),intertwine hp hg (uniform_ok n),
      keep_apply _ hx,keep_apply _ hx,keep_apply _ hx,Pi.zero_apply]
    let f := (10:ℝ) • (Green.op (5/11) n *ᵥ uniform n) -
      (9:ℝ) • (Green.op (9/20) n *ᵥ uniform n) + (2/45 * ((n+3:ℕ):ℝ)) • uniform n
    have hz : f = 0 := by
      funext y
      by_cases hy : negative y
      · have e := interpolate (uniform n) hy
        rw [uniform_half] at e
        exact e.symm
      simp only [f,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
        supports_op _ (uniform_ok n) _ hy,uniform_ok n _ hy,mul_zero,sub_zero,add_zero,
        Pi.zero_apply]
    have e := congrFun (congrArg (fun b => P *ᵥ b) hz) x
    simpa only [f,mulVec_add,mulVec_sub,mulVec_smul,mulVec_zero,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using e
  exact supports_op _ (keep_ok _) x hx

end
end Theory.KitaevPauli.Ring.GreenLimit
