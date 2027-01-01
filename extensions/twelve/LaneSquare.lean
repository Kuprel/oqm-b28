import LaneTile

/-!
# Assembling an upper triangle of square comparisons
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def square (Y : Cube n → ℕ) (P Q : Part n m) : Bool :=
  allRows m fun i => ends Y P Q i 98 98 && ends Y P Q i 98 174 &&
    ends Y P Q i 174 98 && ends Y P Q i 174 174

def Passes (Y : Cube n → ℕ) (P Q : Part n m) : Prop :=
  ∀ i j, valid 98 174 (decode Y) (P.idx i) (Q.idx j) = true

theorem square_passes (hn : n ≤ 127) {Y : Cube n → ℕ} (hy : Compact Y) {P Q : Part n m}
    (h : square Y P Q = true) : Passes Y P Q := by
  rw [square,rows_iff] at h
  simp only [Bool.and_eq_true] at h
  intro i j
  obtain ⟨⟨⟨ll,lr⟩,rl⟩,rr⟩ := h i
  rw [valid,decide_eq_true_eq,raw,raw,max_add,add_max,add_max,
    max_lt_iff,max_lt_iff,max_lt_iff]
  exact ⟨⟨ends_entry (by decide) (by decide) hn hy ll j,
    ends_entry (by decide) (by decide) hn hy lr j⟩,
    ⟨ends_entry (by decide) (by decide) hn hy rl j,
    ends_entry (by decide) (by decide) hn hy rr j⟩⟩

theorem valid_reverse {Y : Data n} {i j : Cube n} (h : valid 98 174 Y i j = true) :
    valid 98 174 Y j i = true := by
  have hg : applyInt 1 0 n (basis i) j = applyInt 1 0 n (basis j) i := by
    apply Int.cast_injective (α:=ℝ)
    rw [basis_entry,basis_entry]
    exact congrArg (fun A => A i j) (direction_symm n)
  rwa [valid,add_comm,hg]

theorem Passes.swap {Y : Cube n → ℕ} {P Q : Part n m}
    (h : Passes Y P Q) : Passes Y Q P := fun i j => valid_reverse (h j i)

theorem glue {Y : Cube n → ℕ} {P Q : Part n (m+1)}
    (ll : Passes Y P.left Q.left) (lr : Passes Y P.left Q.right)
    (rl : Passes Y P.right Q.left) (rr : Passes Y P.right Q.right) :
    Passes Y P Q := by
  intro i j
  cases i <;> cases j
  · exact ll _ _
  · exact lr _ _
  · exact rl _ _
  · exact rr _ _

theorem triangle {Y : Cube n → ℕ} {P : Part n (m+1)}
    (ll : Passes Y P.left P.left) (lr : Passes Y P.left P.right)
    (rr : Passes Y P.right P.right) : Passes Y P P :=
  glue ll lr lr.swap rr

theorem compact_of_small {Y : Cube n → ℕ}
    (h : allRows n (fun i => small n (Y i)) = true) : Compact Y := by
  rw [rows_iff] at h
  exact ⟨fun i => (small_entry (h i) i).1,fun i j => (small_entry (h i) j).2⟩

theorem full_strict {Y : Cube n → ℕ} (h : Passes Y (.full n) (.full n)) :
    StrictMonoOn (fun x => x * signal x n) (Icc (98/1000) (174/1000)) :=
  ConeTest.strict (by norm_num) (valid_cert 98 174 _ h)

end
end Theory.KitaevCut.Lane
