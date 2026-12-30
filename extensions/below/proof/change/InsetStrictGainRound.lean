import InsetStrictGainAligned

/-!
# Conversion to the 112-bit integer tests
-/
set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open Machine.StrictStorage (full twice eps)
noncomputable section

def Near (x : ℝ) (z : ℤ) := |x - real z| ≤ 1/2^110

theorem floor_112 {x y : ℤ} {r : ℝ} (hy : 0 < y)
    (he : r = ((x:ℝ)/y)/2^112) : |r - real (x/y)| ≤ 1/2^112 := by
  rw [he,real,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^112)]
  exact div_le_div_of_nonneg_right (StrictStorage.div_bound hy) (by positivity)

theorem floor_near {x y : ℤ} {r : ℝ} (hy : 0 < y)
    (he : r = ((x:ℝ)/y)/2^112) : Near r (x/y) :=
  (floor_112 hy he).trans (by norm_num)

theorem close_near {a b : ℝ} {z : ℤ} (ha : |a-b| ≤ 8*(1/2^180))
    (hb : |b-real z| ≤ 1/2^112) : Near a z := by
  unfold Near
  rw [abs_le]
  have h := abs_le.mp ha
  have h' := abs_le.mp hb
  constructor <;> linarith only [h,h']

theorem zero_near : Near 0 0 := by norm_num [Near,real]
theorem one_near : Near 1 (2^112) := by norm_num [Near,real]

theorem out_near {x : ℝ} {z : ℤ} (h : |x-full z| ≤ 1/2^180) : Near x (z/2^120) := by
  refine close_near (h.trans (by norm_num)) (floor_112 (by positivity) ?_)
  rw [full]
  push_cast
  ring

namespace Rate

def rad (r : Rate) := (r.num:ℝ) / r.den
def limit (r : Rate) := (r.cap:ℝ) / 1000000

structure Good (r : Rate) : Prop where
  den : 0 < r.den
  num : 0 < r.num
  low : 1 < r.rad
  high : r.rad ≤ 2

variable {r : Rate}

theorem price_near (r : Rate) : Near r.limit r.price := by
  refine floor_near (by decide) ?_
  rw [limit]
  push_cast
  ring

theorem Good.minus_near (h : Good r) : Near (-r.limit/r.rad) r.minusPrice := by
  have hd : (0:ℝ) < r.den := by exact_mod_cast h.den
  have hn : (0:ℝ) < r.num := by exact_mod_cast h.num
  refine floor_near (mul_pos (by decide) h.num) ?_
  rw [limit,rad]
  push_cast
  field_simp
  norm_num

theorem Good.lag_near (h : Good r) : Near (-1/r.rad) r.lag := by
  have hd : (0:ℝ) < r.den := by exact_mod_cast h.den
  have hn : (0:ℝ) < r.num := by exact_mod_cast h.num
  refine floor_near h.num ?_
  rw [rad]
  push_cast
  field_simp
  norm_num

theorem Good.move_near (h : Good r) (z : ℤ) : Near (r.rad*((z:ℝ)/2^84)) (r.move z) := by
  refine floor_near h.den ?_
  rw [rad]
  push_cast
  ring

theorem Good.pair_near (h : Good r) {x : ℝ} {z : ℤ} (hx : |x-twice z| ≤ 1/2^180) :
    Near (-2*r.rad*x) (r.pair z) := by
  refine close_near (b := -2*r.rad*twice z) ?_
    (floor_112 (mul_pos h.den (by positivity)) ?_)
  · rw [← _root_.mul_sub,abs_mul]
    apply mul_le_mul _ hx (abs_nonneg _) (by norm_num)
    rw [abs_mul,abs_of_pos (by linarith [h.low] : 0 < r.rad)]
    norm_num
    linarith [h.high]
  · rw [rad,twice]
    push_cast
    ring

theorem Good.delay_near (h : Good r) {x : ℝ} {z : ℤ} (hx : |x-full z| ≤ 1/2^180) :
    Near (-2*r.rad^2*x) (r.delay z) := by
  refine close_near (b := -2*r.rad^2*full z) ?_
    (floor_112 (mul_pos (pow_pos h.den 2) (by positivity)) ?_)
  · rw [← _root_.mul_sub,abs_mul]
    apply mul_le_mul _ hx (abs_nonneg _) (by norm_num)
    rw [abs_mul,abs_of_nonneg (sq_nonneg r.rad)]
    norm_num
    nlinarith [h.low,h.high]
  · rw [rad,full]
    push_cast
    ring

theorem Good.delayed_near (h : Good r) (z : ℤ) :
    Near (-2*r.rad^2*twice z) (r.delayed z) := by
  refine floor_near (mul_pos (pow_pos h.den 2) (by positivity)) ?_
  rw [rad,twice]
  push_cast
  ring

theorem Good.first_near (h : Good r) {x : ℝ} {z : ℤ}
    (hx : |x-full z/100000| ≤ 4*(1/2^180)) : Near (r.rad*x) (r.first z) := by
  refine close_near (b := r.rad*(full z/100000)) ?_
    (floor_112 (mul_pos (mul_pos (by decide) h.den) (by positivity)) ?_)
  · rw [← _root_.mul_sub,abs_mul,abs_of_pos (by linarith [h.low] : 0 < r.rad)]
    have := mul_le_mul h.high hx (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    linarith
  · rw [rad,full]
    push_cast
    ring

theorem last_near {x : ℝ} {z : ℤ}
    (hx : |x-full z/100000| ≤ 4*(1/2^180)) : Near x (last z) := by
  refine close_near (hx.trans (by norm_num)) (floor_112 (by positivity) ?_)
  rw [full]
  push_cast
  ring

end Rate
end
end Theory.KitaevCut.Inset.Machine.StrictGain
