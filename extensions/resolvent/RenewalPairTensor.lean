import RenewalEndFactor

/-!
# Correlations of two finite expansions

First-bit recurrence matrices act on a vector of unweighted correlations.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem pair_builds {p : I → Series} {q : J → Series} (hp : ∀ i, Fast (p i))
    (hq : ∀ j, Fast (q j)) (x : I → ℝ) (y : J → ℝ) :
    pair 1 (build p x) (build q y) =
      ∑ i, ∑ j, x i * y j * pair 1 (p i) (q j) := by
  have hp1 (i : I) := (hp i).finite
  have hq1 (j : J) := (hq j).finite
  rw [pair_comm,inner_build (by norm_num) hp1 (build_weighted (by norm_num) hq1 _),dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [takeInner,inner_build (by norm_num) hq1 (hp1 i),dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [takeInner,pair_comm (q j),_root_.mul_assoc])

theorem pair_tensors {p : I → Series} {q : J → Series} (hp : ∀ i, Fast (p i))
    (hq : ∀ j, Fast (q j)) (A : Matrix I I ℝ) (B : Matrix J J ℝ) (x : I × J) :
    pair 1 (build p (A x.1)) (build q (B x.2)) =
    (tensors A B *ᵥ fun y => pair 1 (p y.1) (q y.2)) x := by
  rw [pair_builds hp hq,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  rfl

def matched (A : Bool → Matrix I I ℝ) (B : Bool → Matrix J J ℝ) : Joint I J :=
  tensors (A false) (B false) + tensors (A true) (B true)

theorem matched_apply {p : I → Series} {q : J → Series} (hp : ∀ i, Fast (p i))
    (hq : ∀ j, Fast (q j)) (A : Bool → Matrix I I ℝ) (B : Bool → Matrix J J ℝ) (x : I × J) :
    pair 1 (build p (A false x.1)) (build q (B false x.2)) +
    pair 1 (build p (A true x.1)) (build q (B true x.2)) =
    (matched A B *ᵥ fun y => pair 1 (p y.1) (q y.2)) x := by
  rw [matched,Matrix.add_mulVec,Pi.add_apply,pair_tensors hp hq _ _ x,
    pair_tensors hp hq _ _ x]

omit [Fintype I] [Fintype J] in
theorem matched_dual (A : Bool → Matrix I I ℝ) (B : Bool → Matrix J J ℝ) :
    matched (fun c => (A c)ᵀ) (fun c => (B c)ᵀ) = (matched A B)ᵀ := by
  rw [matched,matched,Matrix.transpose_add]
  rfl

theorem build_join (p : I → Series) (x : I → ℝ) (v : Series) :
    build p x ⋆ᵣ v = build (fun i => p i ⋆ᵣ v) x := by
  change joinRight v (build p x) = _
  rw [build,map_sum,build]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

end
end Theory.KitaevCut.Renewal.Ends
