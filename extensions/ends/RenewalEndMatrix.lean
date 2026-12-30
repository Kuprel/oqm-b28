import RenewalEndEntries

/-!
# A single finite matrix for the boundary test

Bilinear correction terms need not be symmetric. The three section
penalties vanish exactly on the boundary triples obtained by splitting
a nonempty input.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix
noncomputable section

variable {I J M N L R : Type}

def atSlot (c : Option Bool) : Triple I J →ₗ[ℝ] Matrix I J ℝ where
  toFun X := X c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def face [Fintype M] [Fintype N] (P : Matrix M M ℝ) (Q : Matrix N N ℝ)
    (A : Triple I J →ₗ[ℝ] Matrix M N ℝ) : Form I J :=
  LinearMap.mk₂ ℝ (fun X Y => trace ((A X)ᵀ * P * A Y * Q))
    (by intros; simp only [map_add,transpose_add,Matrix.add_mul,trace_add])
    (by intros; simp only [map_smul,transpose_smul,Matrix.smul_mul,trace_smul])
    (by intros; simp only [map_add,Matrix.mul_add,Matrix.add_mul,trace_add])
    (by intros; simp only [map_smul,Matrix.mul_smul,Matrix.smul_mul,trace_smul])

theorem face_self [Fintype M] [Fintype N] (P : Matrix M M ℝ) (Q : Matrix N N ℝ)
    (A : Triple I J →ₗ[ℝ] Matrix M N ℝ) (X : Triple I J) :
    face P Q A X X = box P Q (A X) := rfl

variable [Fintype I] [Fintype J]

def vacantMap (a : Side I L) (b : Side J R) : Triple I J →ₗ[ℝ] Matrix Unit Unit ℝ where
  toFun X := a.vac * X none * b.vacᵀ
  map_add' _ _ := by simp only [Pi.add_apply,Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by simp only [Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul]; rfl

def prefixMap (a : Side I L) : Triple I J →ₗ[ℝ] Matrix I J ℝ where
  toFun X := a.drop * X none - (a.bit false * X (some false) + a.bit true * X (some true))
  map_add' _ _ := by simp only [Pi.add_apply,Matrix.mul_add]; abel
  map_smul' _ _ := by simp only [Pi.smul_apply,Matrix.mul_smul,smul_sub,smul_add]; rfl

def suffixMap (b : Side J R) : Triple I J →ₗ[ℝ] Matrix J I ℝ where
  toFun X := b.drop * (X none)ᵀ -
    (b.bit false * (X (some false))ᵀ + b.bit true * (X (some true))ᵀ)
  map_add' _ _ := by simp only [Pi.add_apply,transpose_add,Matrix.mul_add]; abel
  map_smul' _ _ := by
    simp only [Pi.smul_apply,transpose_smul,Matrix.mul_smul,smul_sub,smul_add]
    rfl

variable [DecidableEq I] [DecidableEq J]

def walls (a : Side I L) (b : Side J R) : Form I J :=
  face 1 1 (vacantMap a b) + face 1 1 (prefixMap a) + face 1 1 (suffixMap b)

variable {a : Side I L} {b : Side J R} {s : ℝ}

theorem walls_zero {x y z : Matrix I J ℝ} (h : Visible a b s x y z) :
    walls a b (triple x y z) (triple x y z) = 0 := by
  have hl : prefixMap a (triple x y z) = 0 := sub_eq_zero.mpr h.before
  have hr : suffixMap b (triple x y z) = 0 := sub_eq_zero.mpr h.after
  have hv : vacantMap a b (triple x y z) = 0 := h.vacant
  simp only [walls,LinearMap.add_apply,face_self,hl,hr,hv,box_zero,add_zero]

def adjusted (a : Side I L) (b : Side J R) (f : Forms I J) (C : Form I J)
    (t : ℝ) : Form I J :=
  face f.K f.F (atSlot none) + face f.D (f.H-f.F) (atSlot none) +
  face f.D f.F (atSlot (some false)) + face f.D f.F (atSlot (some true)) +
  C + t • walls a b

def diagonal (C : Form I J) : Correction I J := fun x y z => C (triple x y z) (triple x y z)

theorem AtBoundary.of_matrix (f : Forms I J) (C : Form I J) (t : ℝ)
    (hc : f.corr = diagonal C) (ht : positiveTable a.tag b.tag s (adjusted a b f C t)) :
    AtBoundary a b f s := by
  intro x y z hv
  have h := ht.apply hv.center hv.zero hv.one
  simp only [adjusted,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    walls_zero hv,show t * (0:ℝ) = 0 by ring,add_zero,face_self] at h
  rw [Forms.lower,hc]
  exact h

end
end Theory.KitaevCut.Renewal.Ends
