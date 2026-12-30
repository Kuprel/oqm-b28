import InsetShellSide
import InsetMinorBox

/-!
# Certifying a real form from an integer square factor

A rectangular factor may have any number of rows. The test checks each
residual at precision 2⁻⁵⁴ after allowing a diagonal shift of 2⁻⁴⁰.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Theory.KitaevCut.Inset.Machine.Vault
open Guard Shell Ends Matrix KitaevCheck
noncomputable section

structure Index (I : Type) (n : ℕ) where
  val : I → ℕ
  bound : ∀ i, val i < n
  inj : Function.Injective val

def ord (n : ℕ) : Index (Fin n) n := ⟨Fin.val, Fin.isLt, Fin.val_injective⟩

variable {I J : Type} {m n k u : ℕ}
  {r : Index I m} {q : Index J n}

def Reads (r : Index I m) (q : Index J n) (A : Matrix I J ℝ) (Z : Rect) (u : ℕ) :=
  ∀ i j, A i j = (Z (r.val i) (q.val j):ℝ) / u

def factor (C : Rect) (k i j : ℕ) := total (fun b => C b i * C b j) k

def gap (A C : Rect) (u k i j : ℕ) : ℤ :=
  (A i j * 2^160) - ((factor C k i j + if i = j then 2^120 else 0) * u)

def check (A C : Rect) (u k i j : ℕ) :=
  decide (A i j = A j i) && decide (|gap A C u k i j| ≤ (u:ℤ)*2^106)

def tests (m : ℕ) (A C : Rect) (u k : ℕ) : Bool :=
  every (fun i => every (check A C u k i) m) m

def mat (r : Index I m) (C : Rect) (k : ℕ) : Matrix (Fin k) I ℝ :=
  Matrix.of fun i j => (C i (r.val j):ℝ)/2^80

theorem product (r : Index I m) (C : Rect) (k : ℕ) (i j : I) :
    ((mat r C k)ᵀ * mat r C k) i j = (factor C k (r.val i) (r.val j):ℝ)/2^160 := by
  simp only [Matrix.mul_apply,transpose_apply,mat,of_apply,factor,total_cast,Int.cast_mul,
    Finset.sum_div,div_mul_div_comm]
  norm_num

variable {A : Matrix I I ℝ} {Z C : Rect} [DecidableEq I]

theorem vault_residual (hu : 0 < u) (h : Reads r r A Z u)
    (t : tests m Z C u k) (i j : I) :
    A i j = A j i ∧
    |(A - (mat r C k)ᵀ * mat r C k - (1 / 2^40 : ℝ) • (1 : Matrix I I ℝ)) i j| ≤ 1 / 2^54 := by
  simp only [tests,every_eq] at t
  have z := t _ (r.bound i) _ (r.bound j)
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at z
  refine ⟨by rw [h,h,z.1],?_⟩
  have su : 0 < (u:ℝ) := by exact_mod_cast hu
  have b : |(gap Z C u k (r.val i) (r.val j):ℝ)| ≤ (u:ℝ)*2^106 := by exact_mod_cast z.2
  rw [abs_le] at b ⊢
  rw [Matrix.sub_apply,Matrix.sub_apply,h,product,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  simp only [gap,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_ite,Int.cast_natCast,
    Int.cast_pow,Int.cast_ofNat,Int.cast_zero,r.inj.eq_iff] at b
  by_cases he : i=j <;> simp only [he,ite_true,ite_false] at b ⊢ <;>
    constructor <;> field_simp <;> linarith only [b.1,b.2]

theorem psd [Fintype I] (hu : 0 < u) (hi : Fintype.card I ≤ 8192)
    (h : Reads r r A Z u) (t : tests m Z C u k) : A.PosSemidef := by
  let B := (mat r C k)ᵀ * mat r C k
  have hb : B.PosSemidef := by
    simpa only [B,conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (mat r C k)
  have hf : Aᵀ=A := by ext i j; exact (vault_residual hu h t j i).1
  have hg : (A-B)ᵀ = A-B := by
    rw [transpose_sub,hf]
    rw [show Bᵀ = B from (conjTranspose_eq_transpose_of_trivial B).symm.trans hb.isHermitian.eq]
  have bound : Minor.Box ((A-B) - (1 / 2^40 : ℝ) • 1) (1/2^54) :=
    fun i j => (vault_residual hu h t i j).2
  have hx : (1/2^54:ℝ) * Fintype.card I < 1/2^40 := by
    have hn : (Fintype.card I:ℝ) ≤ 8192 := by exact_mod_cast hi
    linarith
  simpa only [sub_add_cancel] using ((bound.strict hg (by norm_num) hx).posSemidef.add hb)

end
end Theory.KitaevCut.Inset.Machine.Vault
