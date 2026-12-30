import InsetArrayMatch

/-!
# Integer linear expressions

The bound on the coefficients is carried through the computation.
The exact integer comparison is therefore a check of an identity of
linear expressions over the real numbers.
-/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Slot
open Matrix Finset

structure Form where
  code : ℤ
  cap : ℕ
  entry : ℕ → ℤ

namespace Form

def nil : Form := ⟨0,0,fun _ => 0⟩
def atPos (i : ℕ) : Form := ⟨(radix:ℤ)^i,1,fun j => if i=j then 1 else 0⟩
def add (A B : Form) : Form :=
  ⟨A.code+B.code,A.cap+B.cap,fun j => A.entry j+B.entry j⟩
def sub (A B : Form) : Form :=
  ⟨A.code-B.code,A.cap+B.cap,fun j => A.entry j-B.entry j⟩
def mul (c : ℤ) (A : Form) : Form :=
  ⟨c*A.code,c.natAbs*A.cap,fun j => c*A.entry j⟩
def total (f : ℕ → Form) : ℕ → Form
  | 0 => nil
  | n+1 => (total f n).add (f n)

def valid (n : ℕ) (A : Form) :=
  A.code = pack n A.entry ∧ ∀ j < n, |A.entry j| ≤ (A.cap:ℤ)

noncomputable def run (n : ℕ) (x : ℕ → ℝ) (A : Form) :=
  ∑ j ∈ range n, (A.entry j:ℝ) * x j

variable {A B : Form} {i n : ℕ}

theorem nil_ok (n : ℕ) : valid n nil := by simp [valid,nil,pack]

theorem pos_ok (h : i < n) : valid n (atPos i) := by
  constructor
  · simp [atPos,pack,ite_mul,h]
  · intro j _
    simp only [atPos]; split <;> simp

theorem valid.plus (ha : valid n A) (hb : valid n B) : valid n (A.add B) := by
  constructor
  · simp only [add,pack_add,ha.1,hb.1]
  · intro j hj
    simp only [add,Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add (ha.2 _ hj) (hb.2 _ hj))

theorem valid.minus (ha : valid n A) (hb : valid n B) : valid n (A.sub B) := by
  constructor
  · simp only [sub,pack_sub,ha.1,hb.1]
  · intro j hj
    simp only [sub,Nat.cast_add]
    exact (abs_sub ..).trans (add_le_add (ha.2 _ hj) (hb.2 _ hj))

theorem valid.by_int (ha : valid n A) (c : ℤ) : valid n (mul c A) := by
  constructor
  · simp only [mul,pack_mul,ha.1]
  · intro j hj
    simp only [mul,Nat.cast_mul,Int.natCast_natAbs,abs_mul]
    exact mul_le_mul_of_nonneg_left (ha.2 _ hj) (abs_nonneg _)

theorem total_ok {f : ℕ → Form} {m : ℕ} (hf : ∀ j < m, valid n (f j)) :
    valid n (total f m) := by
  induction m with
  | zero => exact nil_ok _
  | succ m ih => exact (ih (fun j hj => hf _ (by omega))).plus (hf _ (by omega))

variable (A B : Form) (x : ℕ → ℝ) (n : ℕ)

theorem run_nil : nil.run n x = 0 := by simp [run,nil]

theorem run_pos {i : ℕ} (h : i < n) : (atPos i).run n x = x i := by
  simp [run,atPos,ite_mul,h]

theorem run_add : (A.add B).run n x = A.run n x + B.run n x := by
  simp only [run,add,Int.cast_add,_root_.add_mul,sum_add_distrib]

theorem run_sub : (A.sub B).run n x = A.run n x - B.run n x := by
  simp only [run,sub,Int.cast_sub,_root_.sub_mul,sum_sub_distrib]

theorem run_mul (c : ℤ) : (mul c A).run n x = (c:ℝ)*A.run n x := by
  simp only [run,mul,Int.cast_mul,_root_.mul_assoc,Finset.mul_sum]

theorem run_total (f : ℕ → Form) (m : ℕ) :
    (total f m).run n x = ∑ k ∈ range m, (f k).run n x := by
  induction m with
  | zero => simp [total,run_nil]
  | succ m ih => rw [total,run_add,ih,sum_range_succ]

variable {A B n}

theorem valid.identity (ha : valid n A) (hb : valid n B)
    (hc : A.cap + B.cap < radix) (h : A.code = B.code) :
    A.run n x = B.run n x := by
  rw [ha.1,hb.1] at h
  have hs := pack_unique h (fun i hi => by
    have := (ha.minus hb).2 i hi
    simp only [sub,Nat.cast_add] at this
    exact this.trans_lt (by exact_mod_cast hc))
  exact sum_congr rfl (fun j hj => by rw [hs _ (mem_range.mp hj)])

theorem valid.tight_bound {r : ℕ} (ha : valid n A)
    (hr : 0 < r) (hs : 4*r ≤ radix) (hc : 4*A.cap ≤ radix)
    (h : tight n r A.code = true) : ∀ j < n, |A.entry j| ≤ (r:ℤ) := by
  rw [ha.1] at h
  exact tight_ok hr hs (fun j hj => by have := ha.2 j hj; omega) h

end Form
end Theory.KitaevCut.Inset.Machine.Iron.Slot
