import LinearStep

/-!
# The sum of the singly translated copies of the ground vector
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LinearPass
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Reach
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x y u : Vec n}

def spread (x : Vec n) : Vec n := ∑ i ∈ range (n+1), bit i x

theorem extra_bit (x : Vec n) (hi : n ≤ i) : bit i x = x := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      apply sides_eq
      · rw [(bit_succ ..).1,ih _ (by omega : n ≤ i)]
      · rw [(bit_succ ..).2,ih _ (by omega : n ≤ i)]

theorem spread_apply (x : Vec n) (a : Cube n) :
    spread x a = ∑ i ∈ range (n+1), bit i x a := by rw [spread,Finset.sum_apply]

theorem spread_vac (x : Vec n) : spread x (vac n) = singleSum x + x (vac n) := by
  induction n with
  | zero =>
    rw [spread,sum_range_one,extra_bit _ le_rfl]
    exact (zero_add _).symm
  | succ n ih =>
    rw [spread_apply,sum_range_succ',single_step]
    have e : (∑ i ∈ range (n+1), bit (i+1) x (vac (n+1))) = spread (kept x) (vac n) := by
      rw [spread_apply]
      exact sum_congr rfl fun i _ => rfl
    rw [e,ih]
    change singleSum (kept x) + kept x (vac n) + kept (bit 0 x) (vac n) =
      _ + kept x (vac n)
    rw [bit0,(halves_T _).1]
    ring

theorem spread_root (hu : Good (D t n) u 0) :
    t * spread u (vac n) = u (vac n) := by
  have h := vac_apply t u
  rw [hu.eig,zero_smul,Pi.zero_apply] at h
  rw [spread_vac]
  linarith only [h]

theorem bit_le_spread (hx : 0 ≤ x) (i : ℕ) : bit i x ≤ spread x := by
  have h (j : ℕ) (hj : j ≤ n) : bit j x ≤ spread x :=
    single_le_sum (f:=fun k => bit k x) (fun k _ => bit_pos k hx)
      (mem_range.mpr (Nat.lt_succ_of_le hj))
  by_cases hi : i ≤ n
  · exact h _ hi
  · convert h n le_rfl using 1
    rw [extra_bit x (le_of_not_ge hi),extra_bit x (le_refl n)]

theorem spread_pos (hx : 0 ≤ x) : 0 ≤ spread x :=
  (bit_pos 0 hx).trans (bit_le_spread hx _)

theorem growth (ht : 0 < t) (ht' : t ≤ 1) (hu : Good (D t n) u 0) (hK : Bounded u K) :
    walk n t *ᵥ spread u ≤ (scale n t + 12*K) • spread u := by
  rw [spread,mulVec_sum,Finset.smul_sum]
  exact Finset.sum_le_sum (fun i _ => growth_bit ht ht' hu hK i)

end
end Theory.KitaevCut.LinearPass
