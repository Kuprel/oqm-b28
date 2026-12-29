import DualNoise
import Kitaev.Cut.SmallN

/-! Read a three-bit operator from the four singleton rows, with a final spectator bit. -/
set_option autoImplicit false
set_option maxHeartbeats 410000
namespace Theory.KitaevCut.Window.Dual
open Finset
noncomputable section

def rowOf (i : ℕ) : ℕ := if i = 0 then 12 else if i = 1 then 13 else if i = 2 then 17 else 16
def tag (i : ℕ) : ℕ := if i = 12 then 0 else if i = 13 then 1 else if i = 17 then 2 else if i = 16 then 3 else 4
def key (α : ℕ) := α/42 + 2 * tag (α%42/2)
def tagged (M : Mat) : Mat := fun α β => if α%2 = β%2 then mask M (key α) (key β) else 0

theorem codekey {a i b : ℕ} (_ha : a < 2) (hi : i < 21) (hb : b < 2) :
    key (a*(2*21)+(2*i+b)) = a+2*tag i ∧ (a*(2*21)+(2*i+b))%2 = b := by
  unfold key
  rw [show (a*(2*21)+(2*i+b))/42 = a by omega, show (a*(2*21)+(2*i+b))%42/2 = i by omega]
  exact ⟨rfl, by omega⟩

variable {F : Fam 21 (4+1)}

def Singles (F : Fam 21 (4+1)) : Prop :=
  ∀ i < 4, ∀ k, ∀ w < 2^(4+1+k), F.V k (rowOf i) w = if w = i then 1 else 0

theorem read_once (s : Singles F) {w : ℕ} (hw : w < 2^14) (A : ℕ → ℝ) (dead : ∀ j, 4 ≤ j → A j = 0) :
    ∑ i ∈ range 21, A (tag i) * F.V 9 i w = A w := by
  have inv : ∀ i < 21, tag i < 4 → rowOf (tag i) = i := by decide
  have term : ∀ i < 21, tag i ≠ w → A (tag i) * F.V 9 i w = 0 := by
    intro i hi ne
    by_cases c : tag i < 4
    · have v := s (tag i) c 9 w hw
      rw [inv i hi c, ite_eq_right (Ne.symm ne)] at v
      rw [v, mul_zero]
    · rw [dead _ (by omega), zero_mul]
  by_cases c : w < 4
  · have h : ∀ i < 4, rowOf i < 21 ∧ tag (rowOf i) = i := by decide
    rw [sum_eq_single_of_mem (rowOf w) (mem_range.mpr (h w c).1), (h w c).2, s w c 9 w hw, ite_eq_left rfl, mul_one]
    intro i hi ne
    refine term i (mem_range.mp hi) ?_
    intro eq
    exact ne (by rw [← eq, inv i (mem_range.mp hi) (by omega)])
  · rw [dead w (by omega)]
    refine sum_eq_zero fun i hi => ?_
    by_cases eq : tag i = w
    · rw [eq, dead _ (by omega), zero_mul]
    · exact term i (mem_range.mp hi) eq

theorem low_bits (x : ℕ) : x%2+2*(x/2%2^14) = x%2^15 := by
  have e := Nat.mod_add_div (x%2^15) 2
  rw [show (2:ℕ)^15 = 2*2^14 by decide, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _), Nat.mod_mul_right_div_self] at e
  exact e

theorem endbit {x : ℕ} (hx : x < 2^(4+1+9+2)) : x/2/2^14 < 2 := by
  rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by decide)]
  exact hx

theorem both (s : Singles F) (A B : Mat) {a b : ℕ} (ha : a < 2^14) (hb : b < 2^14)
    (eq : ∀ i < 21, ∀ j < 21, B i j = A (tag i) (tag j))
    (dead : ∀ i j, 4 ≤ i ∨ 4 ≤ j → A i j = 0) :
    ∑ i ∈ range 21, ∑ j ∈ range 21, B i j * (F.V 9 i a * F.V 9 j b) = A a b := by
  refine Eq.trans ?_ (read_once s ha (fun i => A i b) fun i hi => dead i b (Or.inl hi))
  refine sum_congr rfl fun i hi => ?_
  have H := read_once s hb (A (tag i)) fun t ht => dead _ t (Or.inr ht)
  refine Eq.trans ?_ (congrArg (· * F.V 9 i a) H)
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [eq i (mem_range.mp hi) j (mem_range.mp hj), mul_assoc, mul_comm (F.V 9 i a)]

def lookup (M : Mat) (x y i j : ℕ) : ℝ :=
  if x/2^15 = y/2^15 then mask M (x%2+2*i) (y%2+2*j) else 0

theorem lookup_dead (M : Mat) (x y i j : ℕ) (h : 4 ≤ i ∨ 4 ≤ j) : lookup M x y i j = 0 := by
  rw [lookup, mask]
  split_ifs <;> first | rfl | omega

theorem entry (M : Mat) {x y : ℕ} (hx : x < 2^(4+1+9+2)) (hy : y < 2^(4+1+9+2))
    (i : ℕ) (hi : i < 21) (j : ℕ) (hj : j < 21) :
    tagged M (x%2*(2*21)+(2*i+x/2/2^14)) (y%2*(2*21)+(2*j+y/2/2^14)) =
      lookup M x y (tag i) (tag j) := by
  obtain ⟨u, v⟩ := codekey (Nat.mod_lt x (by decide : 0 < 2)) hi (endbit hx)
  obtain ⟨w, z⟩ := codekey (Nat.mod_lt y (by decide : 0 < 2)) hj (endbit hy)
  rw [tagged, u, v, w, z, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, show (2:ℕ)*2^14 = 2^15 by decide]
  rfl

theorem read_tagged (s : Singles F) (M : Mat) {x y : ℕ} (hx : x < 2^(4+1+9+2)) (hy : y < 2^(4+1+9+2)) :
    F.LV (tagged M) 9 x y = rgt (12+3) (mask M) x y := by
  let B := fun i j => tagged M (x%2*(2*21)+(2*i+x/2/2^14)) (y%2*(2*21)+(2*j+y/2/2^14))
  have h := both s (lookup M x y) B (Nat.mod_lt (x/2) (by decide : 0 < 2^14))
    (Nat.mod_lt (y/2) (by decide : 0 < 2^14)) (entry M hx hy) (lookup_dead M x y)
  rw [lookup, low_bits, low_bits] at h
  exact h

end
end Theory.KitaevCut.Window.Dual
