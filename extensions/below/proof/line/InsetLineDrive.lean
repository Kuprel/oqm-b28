import InsetLinePulse

/-!
# The two families of correlations

Each side needs a column for the prefix correlations moving in each
direction. The two recursions below differ only in their starting matrix
and their input columns.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Theory.KitaevCut.Inset.Ends.Line
open Matrix
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [DecidableEq I]

def offset (a : Basis I) (C : Matrix I J ℝ) (i : I) (j : J) : Series :=
  build (a.response true i) (fun x => C x j)

omit [Fintype J] in
theorem offset_nil (a : Basis I) (C : Matrix I J ℝ) (i : I) (j : J) :
    offset a C i j [] = C i j :=
  trim_col a i (fun x => C x j)

omit [Fintype J] in
theorem offset_snoc (a : Basis I) (C : Matrix I J ℝ) (i : I) (j : J) (d : Bool) :
    snoc d (offset a C i j) = build (fun k => offset a C k j) (a.trans d i) := by
  simp only [offset,← Basis.reset_col,snoc_col]
  rfl

def drive (a : Basis I) (C : Matrix I J ℝ) (g : J → Series) (i : I) :=
  ∑ j, g j ⋆ᵣ offset a C i j

theorem drive_nil (a : Basis I) (C : Matrix I J ℝ) (g : J → Series) :
    vec (drive a C g) [] = C *ᵥ vec g [] := by
  funext i
  simp only [vec,drive,Finset.sum_apply,mul_nil,offset_nil,mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem drive_snoc (a : Basis I) (C : Matrix I J ℝ) (g : J → Series)
    (d : Bool) (w : Word) :
    vec (drive a C g) (w ++ [d]) =
      a.trans d *ᵥ vec (drive a C g) w + C *ᵥ vec g (w ++ [d]) := by
  funext i
  have cv (j : J) : g j ⋆ᵣ build (fun k => offset a C k j) (a.trans d i) =
      build (fun k => g j ⋆ᵣ offset a C k j) (a.trans d i) :=
    build_linear (joinLeft (g j)) _ _
  change endStep d (∑ j, g j ⋆ᵣ offset a C i j) w = _
  rw [map_sum,Finset.sum_apply]
  simp only [show ⇑(endStep d) = snoc d from rfl,snoc_mul,offset_nil,offset_snoc,cv,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,build_at,
    mulVec,dotProduct,drive,vec,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

variable (a : Basis I) (r : Basis K) (T : Matrix I K ℝ) (Y : Matrix I I ℝ)

def gram := Matrix.of (fun i k => common a r (i,k))

def feed := push Tᵀ (a.col true)

def short (left : Bool) (e : ℝ) :=
  shocks a left e + drive a (gram a r) (feed a T)

theorem short_start (left : Bool) (e : ℝ) :
    vec (short a r T left e) [] = (gram a r * Tᵀ) *ᵥ a.seed := by
  have he (f g : I → Series) : vec (f+g) [] = vec f [] + vec g [] := rfl
  rw [short,he,shock_start,zero_add,drive_nil,feed,push_at,mulVec_mulVec]
  rfl

theorem short_next (ha : a.Valid) (left : Bool) (e : ℝ) (d : Bool) (w : Word) :
    vec (short a r T left e) (w ++ [d]) =
      a.trans d *ᵥ vec (short a r T left e) w +
      (gram a r * Tᵀ) *ᵥ (a.trans d *ᵥ vec (a.col true) w) +
      forcing a left e d (vec (a.col true) w) (masked a w) (turned a w) := by
  have he (f g : I → Series) (u : Word) : vec (f+g) u = vec f u + vec g u := rfl
  rw [short,he,he,shock_next ha,drive_snoc,mulVec_add,feed,push_at,track,
      mulVec_mulVec (a.trans d *ᵥ vec (a.col true) w)]
  abel

variable [DecidableEq K]
omit [DecidableEq I] in
def extra := drive r (gram a r)ᵀ (push Y (a.col true))

omit [DecidableEq I] in
theorem extra_start :
    vec (extra a r Y) [] = ((gram a r)ᵀ * Y) *ᵥ a.seed := by
  rw [extra,drive_nil,push_at,mulVec_mulVec]
  rfl

omit [DecidableEq I] in
theorem extra_next (d : Bool) (w : Word) :
    vec (extra a r Y) (w ++ [d]) = r.trans d *ᵥ vec (extra a r Y) w +
      ((gram a r)ᵀ * Y) *ᵥ (a.trans d *ᵥ vec (a.col true) w) := by
  rw [extra,drive_snoc,push_at,track,mulVec_mulVec (a.trans d *ᵥ vec (a.col true) w)]

end
end Theory.KitaevCut.Inset.Ends.Line
