import PackFormRadix

/-! Integer matrix actions and entrywise bounds under composition. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.PackForm
open KinkMatrix Matrix Finset
noncomputable section

variable {n i j m k : ℕ} {a b : ℤ}

abbrev Vec (n : ℕ) := Cube n → ℤ

def act (A : ZM n m) (x : Vec m) : Vec n := fun i => total m (fun j => A i j * x j)

noncomputable def peak : ∀ n, Vec n → ℤ
  | 0, x => x ()
  | n+1, x => max (peak n (x ∘ Sum.inl)) (peak n (x ∘ Sum.inr))

theorem single (x : Vec n) (i : Cube n) : x i ≤ peak n x := by
  induction n with
  | zero => cases i; exact le_rfl
  | succ n ih =>
    rw [peak]
    cases i with
    | inl i => exact (ih (x ∘ Sum.inl) i).trans (le_max_left _ _)
    | inr i => exact (ih (x ∘ Sum.inr) i).trans (le_max_right _ _)

theorem cap {x : Vec n} (h : ∀ i, |x i| ≤ a) : |total n x| ≤ (2:ℤ)^n*a := by
  induction n with
  | zero => simpa [total] using h ()
  | succ n ih =>
    rw [total,pow_succ]
    refine (abs_add_le _ _).trans ?_
    linarith only [ih (x := x ∘ Sum.inl) (fun i => h (.inl i)),
      ih (x := x ∘ Sum.inr) (fun i => h (.inr i))]

structure Fast (A : ZM n m) where
  run : Vec m → Vec n
  size : ℤ
  applies : ∀ x, run x = act A x
  bound : ∀ i j, |A i j| ≤ size

variable {A B : ZM n m}

def readMat (A : ZM n m) : Fast A where
  run := act A
  size := peak n (fun i => peak m (fun j => |A i j|))
  applies _ := rfl
  bound i j := (single (fun k => |A i k|) j).trans
    (single (fun u => peak m (fun v => |A u v|)) i)

def add (X : Fast A) (Y : Fast B) : Fast (plus A B) where
  run x i := X.run x i + Y.run x i
  size := X.size + Y.size
  applies x := by
    funext i
    simp only [X.applies,Y.applies,act,plus,total_eq,add_mul,Finset.sum_add_distrib]
  bound i j := (abs_add_le _ _).trans (add_le_add (X.bound i j) (Y.bound i j))

def diff (X : Fast A) (Y : Fast B) : Fast (KinkMatrix.sub A B) where
  run x i := X.run x i - Y.run x i
  size := X.size + Y.size
  applies x := by
    funext i
    simp only [X.applies,Y.applies,act,KinkMatrix.sub,total_eq,sub_mul,Finset.sum_sub_distrib]
  bound i j := (abs_sub _ _).trans (add_le_add (X.bound i j) (Y.bound i j))

def times (a : ℤ) (X : Fast A) : Fast (scale a A) where
  run x i := a * X.run x i
  size := |a| * X.size
  applies x := by
    funext i
    simp only [X.applies,act,scale,total_eq,Finset.mul_sum,mul_assoc]
  bound i j := by
    rw [scale,abs_mul]
    exact mul_le_mul_of_nonneg_left (X.bound i j) (abs_nonneg _)

def compose {A : ZM n k} {B : ZM k m} (X : Fast A) (Y : Fast B) :
    Fast (KinkMatrix.prod A B) where
  run x := X.run (Y.run x)
  size := (2:ℤ)^k * (X.size * Y.size)
  applies x := by
    funext i
    simp only [X.applies,Y.applies,act,KinkMatrix.prod,total_eq,Finset.mul_sum,
      Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm
  bound i j := by
    apply cap
    intro l
    rw [abs_mul]
    exact mul_le_mul (X.bound i l) (Y.bound l j) (abs_nonneg _)
      ((abs_nonneg _).trans (X.bound i l))

end
end Theory.KitaevCut.PackForm
