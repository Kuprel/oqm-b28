import InsetOddForms

/-!
# Reading state-space maps at a common integer scale
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Inset.Machine.Odd
open Guard Shell Matrix KitaevCheck Vault
noncomputable section

variable {I J K L : Type} {m n k l v d : ℕ}
  {r : Index I m} {q : Index J n} {p : Index K k} {z : Index L l}

def both (r : Index I m) (q : Index J n) : Index (I ⊕ J) (m+n) where
  val := Sum.elim r.val (fun j => m+q.val j)
  bound := by
    rintro (i|j)
    · exact (r.bound i).trans_le (by omega)
    · exact Nat.add_lt_add_left (q.bound j) m
  inj := by
    rintro (i|j) (a|b) h <;> simp only [Sum.elim_inl,Sum.elim_inr] at h
    · rw [r.inj h]
    · have := r.bound i; omega
    · have := r.bound a; omega
    · rw [q.inj (Nat.add_left_cancel h)]

def state (n : ℕ) : Index (State (Fin n)) (n+n) :=
  both (ord n) (ord n)

def localIndex (n : ℕ) := both (extra n) (ord n)

theorem blocks {A : Matrix I K ℝ} {B : Matrix I L ℝ}
    {C : Matrix J K ℝ} {D : Matrix J L ℝ} {Z T U V : Rect}
    (a : Reads r p A Z d) (b : Reads r z B T d)
    (c : Reads q p C U d) (e : Reads q z D V d) :
    Reads (both r q) (both p z) (fromBlocks A B C D)
      (rows2 m (cols2 k Z T) (cols2 k U V)) d := by
  unfold Reads at *
  rintro (i|i) (j|j) <;> simp [both,rows2,cols2,r.bound,p.bound,a,b,c,e]

theorem double {A B : Matrix (Fin n) J ℝ} {Z T : Rect}
    (a : Reads (ord n) q A Z d) (b : Reads (ord n) q B T d) :
    Reads (state n) q (fromRows A B) (rows2 n Z T) d := by
  unfold state
  unfold Reads at *
  rintro (i|i) j <;> simp [both,rows2,a,b,ord]

theorem mul {q : Index J k} {A : Matrix I (State (Fin n)) ℝ} {B : Matrix (State (Fin n)) J ℝ} {Z T : Rect}
    (a : Reads r (state n) A Z d) (b : Reads (state n) q B T v) :
    Reads r q (A*B) (times n Z T) (d*v) := by
  intro i j
  unfold Reads at a b
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,a,b,times,mm,Int.cast_add,total_cast,
    Int.cast_mul,Nat.cast_mul,div_mul_div_comm,Finset.sum_div,add_div]
  simp [state,both,ord]

end
end Theory.KitaevCut.Inset.Machine.Odd
