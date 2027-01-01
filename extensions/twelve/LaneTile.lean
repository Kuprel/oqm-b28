import LaneNetwork

/-!
# Square submatrices of packed comparisons
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

/-- A contiguous range of lanes, specified by a prefix of the cube address. -/
structure Part (n m : ℕ) where
  idx : Cube m → Cube n
  cut : ℕ → ℕ
  read : ∀ r j, digit m (cut r) j = digit n r (idx j)

def Part.full (n : ℕ) : Part n n := ⟨id, id, fun _ _ => rfl⟩

def Part.left (P : Part n (m+1)) : Part n m where
  idx i := P.idx (.inl i)
  cut r := (P.cut r) &&& (size m-1)
  read r j := by
    refine Eq.trans ?_ (P.read r (.inl j))
    exact Eq.trans (congrArg (fun z => digit m z j)
      (Nat.and_two_pow_sub_one_eq_mod (P.cut r) (width m))) (digit_left m (P.cut r) j).symm

def Part.right (P : Part n (m+1)) : Part n m where
  idx i := P.idx (.inr i)
  cut r := (P.cut r) >>> width m
  read r j := by
    refine Eq.trans ?_ (P.read r (.inr j))
    exact Eq.trans (congrArg (fun z => digit m z j)
      (Nat.shiftRight_eq_div_pow (P.cut r) (width m))) (digit_right m (P.cut r) j).symm

def tile (P Q : Part n m) (X : Cube n → ℕ) (i : Cube m) := Q.cut (X (P.idx i))

theorem tile_entry (P Q : Part n m) (X : Cube n → ℕ) (i j : Cube m) :
    centered m (tile P Q X i) j = centered n (X (P.idx i)) (Q.idx j) := by
  rw [centered,tile,Q.read]
  rfl

theorem tile_narrow (P Q : Part n m) {X : Cube n → ℕ} (hx : ∀ i, narrow n (X i))
    (i : Cube m) : narrow m (tile P Q X i) := by
  intro j
  rw [tile_entry]
  exact hx _ _

theorem tile_turn_narrow (P Q : Part n m) {X : Cube n → ℕ} (hx : ∀ i, narrow n (X i))
    (i : Cube m) : narrow m (turn m 0 (tile P Q X) i) := by
  intro j
  rw [centered,turn_digit]
  exact tile_narrow P Q hx j i

def ends (Y : Cube n → ℕ) (P Q : Part n m) (i : Cube m) (a b : ℕ) : Bool :=
  compareRows m (tile P Q (product 1 0 n (pulse n)) i)
    (tile P Q (product a 1000 n Y) i) (turn m 0 (tile Q P (product b 1000 n Y)) i)

theorem ends_entry {a b : ℕ} (ha : a ≤ 174) (hb : b ≤ 174)
    (hn : n ≤ 127) {Y : Cube n → ℕ} (hy : Compact Y) {P Q : Part n m} {i : Cube m}
    (h : ends Y P Q i a b = true) (j : Cube m) :
    applyInt a 1000 n (column (decode Y) (Q.idx j)) (P.idx i) +
    applyInt b 1000 n (column (decode Y) (P.idx i)) (Q.idx j) <
      10000000000000 * applyInt 1 0 n (basis (Q.idx j)) (P.idx i) := by
  have g := compare_sound (tile_narrow P Q (pulse_narrow hn) i)
    (tile_narrow P Q (end_narrow ha hn hy) i)
    (tile_turn_narrow Q P (end_narrow hb hn hy) i) h j
  have hn' : n ≤ 255 := by omega
  rw [tile_entry,tile_entry] at g
  unfold centered at g
  rwa [turn_digit,tile,P.read,endpoint_entry ha hn' hy,endpoint_entry hb hn' hy,
    direction_entry hn',add_sub_cancel_left,add_sub_cancel_left,add_sub_cancel_left] at g

end
end Theory.KitaevCut.Lane
