import InsetIronBoard

/-!
# Matrix products by row combinations

The scalar calculation is a finite dot product. The packed calculation
multiplies the same scalars by entire rows. It can also be used with
dependent row addresses, for example the two indices of a tensor.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Theory.KitaevCut.Inset.Machine.Iron.Board
open Finset KitaevCheck
variable {n m k l r : ℕ} {A B : Board}

def mix (k cap : ℕ) (coef : ℕ → ℕ → ℤ) (addr : ℕ → ℕ → ℕ) (B : Board) : Board where
  cell i j := Guard.total (fun t => coef i t * B.cell (addr i t) j) k
  row i := Guard.total (fun t => coef i t * B.row (addr i t)) k
  cap := k * cap * B.cap

theorem Fits.mix_by {f : ℕ → ℕ → ℤ} {p : ℕ → ℕ → ℕ} (hb : Fits l n B)
    (hf : ∀ i < m, ∀ t < k, |f i t| ≤ (r:ℤ))
    (hp : ∀ i < m, ∀ t < k, p i t < l) : Fits m n (mix k r f p B) := by
  refine ⟨fun i hi => ?_,fun i hi j hj => ?_⟩
  · simp only [mix,Guard.total_eq,pack,Finset.sum_mul]
    rw [sum_comm (s := range n)]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [hb.packed _ (hp i hi t (mem_range.mp ht)),pack,Finset.mul_sum]
    simp only [mul_assoc]
  · simp only [mix,Guard.total_eq,Nat.cast_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _t ∈ range k, (r:ℤ)*B.cap := by
        refine Finset.sum_le_sum (fun t ht => ?_)
        rw [abs_mul]
        exact mul_le_mul (hf i hi t (mem_range.mp ht))
          (hb.limit _ (hp i hi t (mem_range.mp ht)) j hj) (abs_nonneg _) (by positivity)
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,mul_assoc]

def prod (k : ℕ) (A B : Board) := mix k A.cap A.cell (fun _ t => t) B

theorem Fits.times (ha : Fits m k A) (hb : Fits k n B) : Fits m n (prod k A B) :=
  hb.mix_by ha.limit (fun _ _ _ ht => ht)

def tProd (k : ℕ) (A B : Board) :=
  mix k A.cap (fun i t => A.cell t i) (fun _ t => t) B

theorem Fits.t_times (ha : Fits k m A) (hb : Fits k n B) : Fits m n (tProd k A B) :=
  hb.mix_by (fun i hi t ht => ha.limit t ht i hi) (fun _ _ _ ht => ht)

def left (k l : ℕ) (A B : Board) :=
  mix k A.cap (fun i t => A.cell (i/l) t) (fun i t => t*l+i%l) B

def right (k l : ℕ) (A B : Board) :=
  mix k A.cap (fun i t => A.cell (i%l) t) (fun i t => i/l*k+t) B

theorem comp_index {i j : ℕ} (hi : i < k) (hj : j < l) : i*l+j < k*l := by
  have := Nat.mul_le_mul_right l hi
  rw [Nat.succ_mul] at this
  omega

theorem Fits.left (ha : Fits m k A) (hb : Fits (k*l) n B) (hl : 0 < l) :
    Fits (m*l) n (left k l A B) := by
  apply hb.mix_by
  · exact fun i hi t ht => ha.limit _ ((Nat.div_lt_iff_lt_mul hl).mpr hi) t ht
  · exact fun i _ _ ht => comp_index ht (Nat.mod_lt i hl)

theorem Fits.right (ha : Fits l k A) (hb : Fits (m*k) n B) (hl : 0 < l) :
    Fits (m*l) n (right k l A B) := by
  apply hb.mix_by
  · exact fun i _ t ht => ha.limit _ (Nat.mod_lt i hl) t ht
  · exact fun i hi t ht => comp_index ((Nat.div_lt_iff_lt_mul hl).mpr hi) ht

end Theory.KitaevCut.Inset.Machine.Iron.Board
