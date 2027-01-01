import LaneFlags

/-!
# A simultaneous strict comparison in every digit
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Lane
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Splice ConeTest
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def compareRows (n w x y : ℕ) : Bool :=
  decide (w < size n) && decide (x < size n) && decide (y < size n) &&
    litFlags n ((w:ℤ) + ((size n:ℤ)-1) - x - y).toNat

def centered (n w : ℕ) (j : Cube n) : ℤ := (digit n w j:ℤ)-bias

def narrow (n w : ℕ) : Prop :=
  ∀ j, |centered n w j| ≤ 2800000000000000000

theorem gap_bounds {w x y : ℕ} (hw : narrow n w) (hx : narrow n x) (hy : narrow n y)
    (j : Cube n) :
    let val : ℤ := (digit n w j:ℤ) + ((radix:ℤ)-1) - digit n x j - digit n y j
    0 ≤ val ∧ val < radix := by
  have h₁ := abs_le.mp (hw j)
  have h₂ := abs_le.mp (hx j)
  have h₃ := abs_le.mp (hy j)
  unfold centered bias at h₁ h₂ h₃
  unfold radix
  dsimp
  omega

theorem compare_sound {w x y : ℕ} (hw : narrow n w) (hx : narrow n x) (hy : narrow n y)
    (h : compareRows n w x y = true) (j : Cube n) :
    centered n x j + centered n y j < centered n w j := by
  simp only [compareRows,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨wh,xh⟩,yh⟩,lit⟩ := h
  have hr := recover (n:=n) (fun i => (digit n w i:ℤ) + ((radix:ℤ)-1) -
    digit n x i - digit n y i) (gap_bounds hw hx hy) j
  rw [pack_sub,pack_sub,pack_add,pack_full,restore wh,restore xh,restore yh] at hr
  have hl := lit_entry lit j
  unfold centered bias
  unfold bias at hl
  unfold radix at hr
  omega

theorem product_narrow {a d : ℤ} (ha : |a| ≤ 174) (hd : |d| ≤ 1000) (hn : n ≤ 127)
    (Y : Cube n → ℕ) (x : Cube n → Cube n → ℤ)
    (he : ∀ i, (Y i:ℤ) = pack n (x i)) (hx : ∀ i j, |x i j| ≤ 10000000000000)
    (i : Cube n) : narrow n (product a d n Y i) := by
  intro j
  rw [centered,product_entry ha hd (by omega) _ _ he hx,add_sub_cancel_left]
  have H := row_bound ha hd n (fun p => x p j) (fun p => hx p j) i
  exact H.trans (by omega)

theorem pulse_narrow (hn : n ≤ 127) (i : Cube n) : narrow n (product 1 0 n (pulse n) i) :=
  product_narrow (by decide) (by decide) hn _ delta (pulse_eq n)
    (fun p q => by unfold delta; split <;> norm_num) i

theorem end_narrow {a : ℕ} (ha : a ≤ 174) (hn : n ≤ 127)
    {Y : Cube n → ℕ} (hy : Compact Y) (i : Cube n) :
    narrow n (product a 1000 n Y i) := by
  apply product_narrow (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast ha)
    (by norm_num) hn Y (fun p q => (decode Y p q:ℤ)) (fun p => (restore (hy.1 p)).symm) _ i
  intro p q
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast hy.2 p q

end
end Theory.KitaevCut.Lane
