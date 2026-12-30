import InsetLineChart
import InsetFormTarget

/-!
# Moments of the two column lists

Both the unrestricted and the empty middle are linear functionals on
word series. Applying a matrix to a column list commutes with taking the
moments of that list.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H]
    {n : ℕ} {u : Series}

def useAt (n : ℕ) (z : Bool) : Series →ₗ[ℝ] ℝ :=
  if z then LinearMap.proj [] else along n (1 : Series)

theorem use_open (n : ℕ) (f : Series) : useAt n false f = nodes n f := by
  change nodes n ((1 : Series)*f) = _
  rw [one_mul]

theorem use_closed (n : ℕ) (f : Series) : useAt n true f = f [] := rfl

theorem seg (hu : Stops n u) (z : Bool) (p q r s : Series) :
    segment z p q r s u u =
    useAt n z (fun w => middleOf p q u w * middleOf r s u w) := by
  cases z
  · rw [segment,clip_false,along_one (hu.middleOf _ _),use_open]
    rfl
  · exact segment_closed _ _ _ _ _ _

def moment (p : I → Series) (q : J → Series) (u : Series) (w : Word) :=
  Matrix.of fun i j => middleOf (p i) (q j) u w

def cut (a : Basis I) (b : Basis J) := moment (a.col true) (b.col false)

theorem cut_states (hu : Stops n u) [DecidableEq I] [DecidableEq J]
    (a : Basis I) (b : Basis J) :
    cut a b u = states (a.side true) (b.side false) n u :=
  Polynomial.cut_states hu a b

def fromLeft (n : ℕ) (u q : Series) (w : Word) : Series →ₗ[ℝ] ℝ :=
  (along n u).comp (joinRight (letter w ⋆ᵣ q))

def fromLast (n : ℕ) (u p : Series) (w : Word) : Series →ₗ[ℝ] ℝ :=
  (along n u).comp ((joinLeft p).comp (joinLeft (letter w)))

theorem left_read (hu : Stops n u) (q : Series) (w : Word) (p : Series) :
    fromLeft n u q w p = middleOf p q u w := (middle_read hu p q w).symm

theorem last_read (hu : Stops n u) (p : Series) (w : Word) (q : Series) :
    fromLast n u p w q = middleOf p q u w := (middle_read hu p q w).symm

theorem apply_build (f : Series →ₗ[ℝ] ℝ) (p : I → Series) (x : I → ℝ) :
    f (build p x) = ∑ i, x i * f (p i) := by
  simp only [build,map_sum,map_smul,smul_eq_mul]

theorem left_build (hu : Stops n u) (p : I → Series) (x : I → ℝ) (q : Series) (w : Word) :
    middleOf (build p x) q u w = ∑ i, x i * middleOf (p i) q u w := by
  simp only [← left_read hu,apply_build]

theorem last_build (hu : Stops n u) (q : J → Series) (x : J → ℝ) (p : Series) (w : Word) :
    middleOf p (build q x) u w = ∑ i, x i * middleOf p (q i) u w := by
  simp only [← last_read hu,apply_build]

omit [Fintype I] [Fintype J] in
theorem left_push (hu : Stops n u) (p : K → Series) (q : J → Series)
    (M : Matrix I K ℝ) (w : Word) :
    moment (push M p) q u w = M * moment p q u w := by
  ext i j
  simp only [moment,push,of_apply,left_build hu,Matrix.mul_apply]

omit [Fintype I] [Fintype J] in
theorem last_push (hu : Stops n u) (p : I → Series) (q : K → Series)
    (M : Matrix J K ℝ) (w : Word) :
    moment p (push M q) u w = moment p q u w * Mᵀ := by
  ext i j
  simp only [moment,push,of_apply,last_build hu,Matrix.mul_apply,transpose_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [Fintype I] [Fintype J] in
theorem reverse_moment (hu : Stops n u) (p : I → Series) (q : J → Series) (w : Word) :
    moment (fun j => reflected (q j)) (fun i => reflected (p i)) (reflected u) w =
      (moment p q u w.reverse)ᵀ := by
  ext i j
  simp only [moment,of_apply,middle_rev hu,transpose_apply,reflected]

theorem reverse_cut (hu : Stops n u) (a : Basis I) (b : Basis J) (w : Word) :
    cut b a (reflected u) w = (cut a b u w.reverse)ᵀ := by
  ext i j
  simp only [cut,moment,of_apply,transpose_apply]
  rw [b.mirror_col i,← twice (a.col false j),middle_rev hu]
  rfl

omit [Fintype I] in
theorem of_push (M : Matrix I H ℝ) (p : H → Series) (f : I → Series)
    (h : ∀ w, M *ᵥ vec p w = vec f w) : push M p = f := by
  funext i w
  exact congrFun ((push_at M p w).trans (h w)) i

end
end Theory.KitaevCut.Inset.Ends.Line
