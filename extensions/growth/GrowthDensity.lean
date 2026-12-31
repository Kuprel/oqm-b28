import GrowthControl

/-!
# A quantitative energy estimate from a single sparse row
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Growth
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real PathGap Central Frontier Probe Filter
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l N d : ℕ} {a b r s t c p q K x y z ε α β : ℝ}

theorem from_height (hx : x ∈ Ioc (0:ℝ) (1/12)) (hd : 666*(d:ℝ)*x ≤ ((n+3:ℕ):ℝ))
    (hj : 6*j ≤ steps n) (hp : High n j)
    (hu : 3*(d:ℝ)*x*(height n (steps n) j - height n (steps n) (focus n x)) ≤
      8*((j:ℝ)-focus n x)) :
    4*(d:ℝ)*x*densityE ((1-x)/2) ≤ 1 := by
  have he := height_energy n hx
  have ht := height_pass (by omega) hp
  have hl : 0 < (steps n:ℝ) := by exact_mod_cast (show 0 < steps n by have := steps_ge n; omega)
  have hj' : 6*(j:ℝ) ≤ steps n := by exact_mod_cast hj
  have hn := mul_le_mul_of_nonneg_right hd (show (0:ℝ) ≤ ((n+3:ℕ):ℝ) by positivity)
  rw [← sq,← Nat.cast_pow,← steps] at hn
  have hh := mul_le_mul_of_nonneg_left (sub_le_sub he ht)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hx.1.le)
  apply le_of_mul_le_mul_left _ hl
  linarith only [hu,hn,hh,hj',Nat.cast_nonneg (α := ℝ) (focus n x)]

theorem capacity_real (hm : 8*d ≤ m) (hm0 : 0 < m) (hx : x ≤ (1:ℝ)/12) :
    666*(d:ℝ)*x ≤ ((sizeIndex m+3:ℕ):ℝ) := by
  rw [size_eq hm0]
  push_cast
  have hh : 8*(d:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm0
  nlinarith only [hh,h1,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) d),
    show 0 ≤ (m:ℝ) by positivity]

theorem Calm.bound (h : Calm m d) (hm : 8*d ≤ m)
    (hx : x ∈ Ioc (0:ℝ) (1/12)) (hd : 4 ≤ d*x)
    (hi : focus (sizeIndex m) x ≤ mark m (extent m)) :
    4*(d:ℝ)*x*densityE ((1-x)/2) ≤ 1 := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h0 => by norm_num [h0] at hd)
  have hm0 : 0 < m := by omega
  have hs := capacity_real hm hm0 hx.2
  have hn : d ≤ steps (sizeIndex m) := by
    have h1 := size_ge hm0
    have h2 : sizeIndex m+3 ≤ (sizeIndex m+3)*(sizeIndex m+3) :=
      by simp
    rw [steps,sq]
    omega
  have hk := mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ steps (sizeIndex m) by
    exact_mod_cast hn) hx.1.le
  have hu : (steps (sizeIndex m):ℝ)*x ≤ focus (sizeIndex m) x := by
    linarith only [index_right (sizeIndex m) x,hd,hk,hx.1]
  exact from_height hx hs (small_mark hm0 (extent_le m)) (in_good.mp (extent_good m)).2
    (control h hm0 (by omega) hd hu hi le_rfl)

theorem Calm.density (h : Calm m d) (hm : 8*d ≤ m)
    (ha : α ∈ Ico (11/24:ℝ) (1/2)) (hd : 4 ≤ d*(1-2*α))
    (hi : sample m (extent m) ≤ α) :
    4*(d:ℝ)*(1-2*α)*densityE α ≤ 1 := by
  have hx : 1-2*α ∈ Ioc (0:ℝ) (1/12) := ⟨by linarith [ha.2],by linarith [ha.1]⟩
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h0 => by norm_num [h0] at hd)
  have ht := index_anti (sizeIndex m) hi
  rw [mark_eq (by omega) (extent_le m)] at ht
  have hh := h.bound hm hx hd ht
  rwa [show (1-(1-2*α))/2 = α by ring] at hh

end
end Theory.KitaevPauli.Ring.Growth
