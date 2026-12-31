import ConeTestColumns

/-!
# Checking every matrix entry from packed natural numbers
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.ConeTest
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def index : ∀ n, Cube n → ℕ
  | 0, _ => 0
  | n+1, .inl i => 2*index n i
  | n+1, .inr i => 2*index n i+1

def unpack (Y : Cube n → ℕ) : Data n :=
  fun i j => (Y j >>> (40*index n i)) % 1099511627776

def allRows : ∀ n : ℕ, (Cube n → Bool) → Bool
  | 0, p => p ()
  | n+1, p => allRows n (fun i => p (.inl i)) && allRows n (fun i => p (.inr i))

theorem rows_iff (p : Cube n → Bool) : allRows n p = true ↔ ∀ i, p i = true := by
  induction n with
  | zero =>
    rw [allRows]
    exact ⟨fun h i => by cases i;exact h,fun h => h ()⟩
  | succ n ih =>
    rw [allRows,Bool.and_eq_true,ih,ih]
    exact ⟨fun h i => by cases i with
      | inl i => exact h.1 i
      | inr i => exact h.2 i,
      fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩⟩

def run (a b : ℕ) (Y : Cube n → ℕ) :=
  allRows n (fun i => allRows n (valid a b (unpack Y) i))

theorem checked {l r : ℕ} (Y : Cube n → ℕ) (h : run l r Y = true) :
    Cert (l/1000) (r/1000) (witness (unpack Y)) := by
  rw [run,rows_iff] at h
  exact valid_cert l r _ (fun i => (rows_iff _).mp (h i))

def leaf (a : ℕ) : Cube 0 → ℕ := fun _ => a

def split (f g : Cube n → ℕ) : Cube (n+1) → ℕ := Sum.elim f g

theorem monotone_of_run (Y : Cube n → ℕ) (h : run 98 174 Y = true) :
    StrictMonoOn (fun x => x * signal x n) (Icc (98/1000) (174/1000)) := by
  have he := checked _ h
  norm_num at he ⊢
  exact ConeTest.strict (by norm_num) he

end
end Theory.KitaevCut.ConeTest
