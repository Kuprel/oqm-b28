import InsetVaultFactor
import InsetVaultPull

/-!
# Scaled integer operations for a pair of boundary storage inequalities
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Theory.KitaevCut.Inset.Machine.Vault
open Guard Shell Ends Matrix KitaevCheck
noncomputable section

variable {I J : Type} {m n k u v : ℕ} {r : Index I m} {q : Index J n}

def mm (k : ℕ) (A B : Rect) (i j : ℕ) := total (fun b => A i b * B b j) k

def cmp (m n : ℕ) (A B : Rect) :=
  every (fun i => every (fun j => decide (A i j = B i j)) n) m

theorem Reads.change {A : Matrix I J ℝ} {Z T : Rect} (h : Reads r q A Z u)
    (e : cmp m n Z T) : Reads r q A T u := by
  simp only [cmp,every_eq,decide_eq_true_eq] at e
  intro i j
  rw [h,e _ (r.bound i) _ (q.bound j)]

theorem Reads.mul {A : Matrix I (Fin k) ℝ} {B : Matrix (Fin k) J ℝ} {Z T : Rect}
    (h : Reads r (ord k) A Z u) (b : Reads (ord k) q B T v) :
    Reads r q (A*B) (mm k Z T) (u*v) := by
  intro i j
  unfold Reads at h b
  simp only [Matrix.mul_apply,h,b,ord,mm,total_cast,Int.cast_mul,Nat.cast_mul,
    div_mul_div_comm,Finset.sum_div]

theorem Reads.tr {A : Matrix I J ℝ} {Z : Rect} (h : Reads r q A Z u) :
    Reads q r Aᵀ (fun i j => Z j i) u := fun i j => h j i

theorem Reads.plus {A B : Matrix I J ℝ} {Z T : Rect} (h : Reads r q A Z u)
    (b : Reads r q B T u) : Reads r q (A+B) (fun i j => Z i j + T i j) u := by
  intro i j
  rw [Matrix.add_apply,h,b,Int.cast_add,add_div]

theorem Reads.minus {A B : Matrix I J ℝ} {Z T : Rect} (h : Reads r q A Z u)
    (b : Reads r q B T u) : Reads r q (A-B) (fun i j => Z i j - T i j) u := by
  intro i j
  rw [Matrix.sub_apply,h,b,Int.cast_sub,sub_div]

theorem Reads.expand {A : Matrix I J ℝ} {Z : Rect} (h : Reads r q A Z u)
    (hv : 0 < v) : Reads r q A (fun i j => Z i j * v) (u*v) := by
  intro i j
  rw [h,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_div_mul_right _ _ (by positivity)]

variable (n : ℕ)
open Ends.Basis

def extra : Index (Extra (Fin n)) (2*n+1) where
  val := Sum.elim (fun _ => 0) (fun x => if x.1 then n+x.2.val+1 else x.2.val+1)
  bound := by
    rintro (_|⟨(_|_),i⟩) <;> simp only [Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,
      ite_false,ite_true] <;> omega
  inj := by
    rintro (_|⟨(_|_),i⟩) (_|⟨(_|_),j⟩) <;> simp [Fin.ext_iff] <;> omega

def port (s : Side) (i j : ℕ) : ℤ :=
  if j=0 then s.seed i * s.unit else if j ≤ n then
    s.trans false i (j-1) else s.trans true i (j-(n+1))

theorem root (s : Side) (hu : 0 < s.unit) :
    Reads (ord n) (extra n) (s.basis n).ports.root (port n s) s.unit := by
  have small (j : Fin n) : j.val+1 ≤ n := by omega
  have big (j : Fin n) : ¬n + j.val + 1 ≤ n := by omega
  have sub (j : Fin n) : n+j.val+1-(n+1)=j.val := by omega
  rintro i (_|⟨(_|_),j⟩) <;> simp [Side.basis,ports,ord,extra,port,small,big,sub];
    field_simp

def children (Z : Rect) (i j : ℕ) : ℤ :=
  if i=0 ∨ j=0 then 0 else if i ≤ n then
    if j ≤ n then Z (i-1) (j-1) else 0
  else if j ≤ n then 0 else Z (i-(n+1)) (j-(n+1))

theorem child (a : Ends.Basis (Fin n)) {F : Matrix (Fin n) (Fin n) ℝ} {Z : Rect}
    (h : Reads (ord n) (ord n) F Z u) :
    Reads (extra n) (extra n) (pull (a.ports.child false) F + pull (a.ports.child true) F)
      (children n Z) u := by
  unfold Reads at h
  have small (j : Fin n) : j.val+1 ≤ n := by omega
  have big (j : Fin n) : ¬n + j.val + 1 ≤ n := by omega
  have sub (j : Fin n) : n+j.val+1-(n+1)=j.val := by omega
  rintro (_|⟨(_|_),i⟩) (_|⟨(_|_),j⟩) <;>
    simp [pull,ports,Matrix.mul_apply,extra,children,h,ord,small,big,sub]

end
end Theory.KitaevCut.Inset.Machine.Vault
