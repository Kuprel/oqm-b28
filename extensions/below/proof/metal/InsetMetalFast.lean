import InsetIronStorage

/-!
# Packed products using unsigned integer arithmetic

Sum the contributions before removing the two row offsets. This keeps
all the large products in the kernel's natural number arithmetic.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal
open Finset Board
open Guard (Rows)

def collect (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (collect f n) (f n)

def bilinear (k r s : ℕ) (x y : ℕ → ℕ) : ℤ :=
  (collect (fun j => Nat.mul (x j) (y j)) k : ℤ) - r*(collect y k : ℤ) -
    (s:ℤ)*((collect x k:ℤ) - k*(r:ℤ))

def pick (x i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight x (Nat.mul 576 i)) (radix-1)

theorem pick_eq (x i : ℕ) : pick x i = digit x i :=
  Nat.and_two_pow_sub_one_eq_mod (x >>> (576*i)) 576

theorem collect_cast (f : ℕ → ℕ) (k : ℕ) :
    (collect f k:ℤ) = ∑ j ∈ range k, (f j:ℤ) := by
  induction k with
  | zero => simp [collect]
  | succ k ih =>
    rw [collect,sum_range_succ]
    change ((collect f k + f k:ℕ):ℤ) = _
    rw [Nat.cast_add,ih]

theorem bilinear_eq (k r s : ℕ) (x y : ℕ → ℕ) :
    bilinear k r s x y = Guard.total (fun j => ((x j:ℤ)-r)*((y j:ℤ)-s)) k := by
  induction k with
  | zero => simp [bilinear,collect,Guard.total]
  | succ k ih =>
    rw [← show Guard.total (fun j => ((x j:ℤ)-r)*((y j:ℤ)-s)) k +
      ((x k:ℤ)-r)*((y k:ℤ)-s) = Guard.total (fun j => ((x j:ℤ)-r)*((y j:ℤ)-s)) (k+1) from rfl,← ih]
    simp only [bilinear,collect,Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_succ]
    ring

variable (k l n : ℕ) (A B : Rows)

def fast (k n : ℕ) (x y : ℕ → Rows) (T : Board) : Board :=
  {T with row := fun i => bilinear k radius (radius*rep n) (x i) (y i)}

def loss := fast k n (fun i t => pick (A t) i) (fun _ => B)
  (tProd k (slab l A) (slab n B))

def advance := fast k n (fun i t => pick (A (i/l)) t) (fun i t => B (t*l+i%l))
  (left k l (slab k A) (slab n B))

def spin := fast k n (fun i t => pick (A (i%l)) t) (fun i t => B (i/l*k+t))
  (right k l (slab k A) (slab n B))

def act (k n : ℕ) (A B : Rows) :=
  fast k n (fun i t => pick (A i) t) (fun _ => B) (prod k (slab k A) (slab n B))

theorem loss_eq : loss k l n A B = tProd k (slab l A) (slab n B) := by
  simp only [loss,fast,bilinear_eq,pick_eq,Nat.cast_mul]
  rfl

theorem advance_eq : advance k l n A B = left k l (slab k A) (slab n B) := by
  simp only [advance,fast,bilinear_eq,pick_eq,Nat.cast_mul]
  rfl

theorem spin_eq : spin k l n A B = right k l (slab k A) (slab n B) := by
  simp only [spin,fast,bilinear_eq,pick_eq,Nat.cast_mul]
  rfl

theorem act_eq : act k n A B = prod k (slab k A) (slab n B) := by
  simp only [act,fast,bilinear_eq,pick_eq,Nat.cast_mul]
  rfl

end Theory.KitaevCut.Inset.Machine.Iron.Metal
