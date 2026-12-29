import ZoneCurve
import Kitaev.Cut.Level

set_option autoImplicit false
namespace Theory.KitaevCut.Zone
open Pack

def xn (w z : ℕ) : ℕ := Nat.sub (Nat.mul 186 (Nat.mul w w)) (Nat.mul 10 (Nat.mul z z))
def yn (w z : ℕ) : ℕ := Nat.mul 73 (Nat.mul w z)
def point (p q : ℕ) : ℕ := Nat.mul 16384 (Nat.mul (Nat.mul p p) (Nat.mul q q))
def modulus (p q : ℕ) : ℕ := Nat.pow (Nat.add (Nat.mul p p) (Nat.mul q q)) 2
def down (w z : ℕ) : ℕ :=
  Nat.div (point (xn w z) (yn w z)) (modulus (xn w z) (yn w z))
def up (w z : ℕ) : ℕ := cond (Nat.ble 4096 (down w z)) 4096 (Nat.succ (down w z))

theorem xn_pos {w z : ℕ} (hw : 0 < w) (hz : z ≤ 2*w) : 0 < xn w z := by
  have h : z*z ≤ 2*w*(2*w) := Nat.mul_le_mul hz hz
  change 0 < 186*(w*w)-10*(z*z)
  exact Nat.sub_pos_of_lt (by nlinarith)

theorem scaled (x y d : ℝ) (h : 0 < x^2+y^2) (hd : 0 < d) :
    16384 * (d*x*(d*x) * (d*y*(d*y))) / (d*x*(d*x)+d*y*(d*y))^2 =
      4096 * (2*y*x/(x^2+y^2))^2 := by
  rw [show d*x*(d*x)+d*y*(d*y) = d^2*(x^2+y^2) by ring, div_pow, mul_div_assoc',
    div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem point_cast (x y : ℕ) : (point x y : ℝ) / modulus x y =
    16384 * ((x:ℝ)*x*((y:ℝ)*y)) / ((x:ℝ)*x+(y:ℝ)*y)^2 := by
  have e : point x y = 16384*(x*x*(y*y)) := rfl
  have e1 : modulus x y = (x*x+y*y)^2 := rfl
  rw [e,e1]
  push_cast; rfl

theorem weight_eq {w z : ℕ} (hw : 0 < w) (hz : z ≤ 2*w) :
    (point (xn w z) (yn w z) : ℝ) / modulus (xn w z) (yn w z) = 4096 * sn ((z:ℝ)/w-1)^2 := by
  have Wp : 0 < (w:ℝ) := by exact_mod_cast hw
  have h : 10*(z*z) ≤ 186*(w*w) := by nlinarith [Nat.mul_le_mul hz hz]
  have e : (xn w z : ℝ) = w^2*a ((z:ℝ)/w-1) := by
    change ((186*(w*w)-10*(z*z) : ℕ):ℝ) = _
    rw [Nat.cast_sub h, a]
    push_cast
    field_simp; ring
  have f : (yn w z : ℝ) = w^2*b ((z:ℝ)/w-1) := by
    change ((73*(w*z) : ℕ):ℝ) = _
    rw [b]; push_cast; field_simp; ring
  rw [point_cast, e, f, sn]
  exact scaled _ _ _ (den_pos _) (by positivity)

theorem down_le {W4 b : ℕ} (hW : 0 < W4) (hb : b ≤ 2*W4) : (down W4 b : ℝ)/4096 ≤ sn ((b:ℝ)/W4 - 1)^2 := by
  have : (down W4 b : ℝ) ≤ (point (xn W4 b) (yn W4 b) : ℝ) / modulus (xn W4 b) (yn W4 b) := Nat.cast_div_le
  rw [weight_eq hW hb] at this
  linarith

theorem sn_sq_le (u : ℝ) : sn u^2 ≤ 1 := by nlinarith [circle u, sq_nonneg (cs u)]

theorem down_le' {W4 b : ℕ} (hW : 0 < W4) (hb : b ≤ 2*W4) : down W4 b ≤ 4096 := by
  have := down_le hW hb
  have := sn_sq_le ((b:ℝ)/W4 - 1)
  have : (down W4 b : ℝ) ≤ 4096 := by linarith
  exact_mod_cast this

theorem up_le (W4 b : ℕ) : up W4 b ≤ 4096 := by
  rw [up]
  cases h : Nat.ble 4096 (down W4 b) with
  | true => simp
  | false =>
    have : ¬ 4096 ≤ down W4 b := fun k => by rw [Nat.ble_eq_true_of_le k] at h; cases h
    show down W4 b + 1 ≤ 4096
    omega

theorem le_up {W4 b : ℕ} (hW : 0 < W4) (hb : b ≤ 2*W4) : sn ((b:ℝ)/W4 - 1)^2 ≤ (up W4 b : ℝ)/4096 := by
  rw [up]
  cases h : Nat.ble 4096 (down W4 b) with
  | true =>
    simp only [Bool.cond_true]; push_cast; linarith [sn_sq_le ((b:ℝ)/W4 - 1)]
  | false =>
    have k : (point (xn W4 b) (yn W4 b) : ℝ) / modulus (xn W4 b) (yn W4 b) < (down W4 b : ℝ) + 1 := by
      have d0 : 0 < modulus (xn W4 b) (yn W4 b) := by
        have : 0 < xn W4 b := xn_pos hW hb
        change 0 < (xn W4 b*xn W4 b + yn W4 b*yn W4 b)^2
        positivity
      rw [div_lt_iff₀ (by exact_mod_cast d0)]
      exact_mod_cast (Nat.div_lt_iff_lt_mul d0).1 (Nat.lt_succ_self (point (xn W4 b) (yn W4 b) / modulus (xn W4 b) (yn W4 b)))
    rw [weight_eq hW hb] at k
    simp only [Bool.cond_false]; push_cast; linarith

def zLlo (T S W4 p s : ℕ) : ℕ := top W4 (Nat.sub (Nat.add W4 (Nat.mul 2 T)) (Nat.add (Nat.add (Nat.mul 4 s) 4) (Nat.sub S (Nat.add (Nat.mul 2 (Nat.add p s)) 2))))
def zLhi (T S W4 p s : ℕ) : ℕ := top W4 (Nat.sub (Nat.add W4 (Nat.mul 2 T)) (Nat.add (Nat.mul 4 s) (Nat.sub S (Nat.add (Nat.mul 2 (Nat.add p s)) 2))))
def zRlo (T S W4 p s : ℕ) : ℕ := top W4 (Nat.sub (Nat.add W4 (Nat.mul 4 p)) (Nat.add (Nat.mul 2 T) (Nat.sub (Nat.add (Nat.mul 2 (Nat.add p s)) 2) S)))
def zRhi (T S W4 p s : ℕ) : ℕ := top W4 (Nat.sub (Nat.add W4 (Nat.add (Nat.mul 4 p) 4)) (Nat.add (Nat.mul 2 T) (Nat.sub (Nat.add (Nat.mul 2 (Nat.add p s)) 2) S)))

variable {T S W4 : ℕ}

theorem angle_L (hW : 0 < W4) (p s : ℕ) :
    (down W4 (zLlo T S W4 p s) : ℝ)/4096 ≤ angle (W4/800) (Tail.crd (((S:ℝ)-T)/400-p/200) ((T:ℝ)/400-(s+1)/200)) ∧
    angle (W4/800) (Tail.crd (((S:ℝ)-T)/400-(p+1)/200) ((T:ℝ)/400-s/200)) ≤ (up W4 (zLhi T S W4 p s) : ℝ)/4096 := by
  have h1 := top_clip (P := W4+2*T) (M := 4*s+4+(S-(2*(p+s)+2)))
    (z := Tail.crd (((S:ℝ)-T)/400-p/200) ((T:ℝ)/400-(s+1)/200)) hW (by
      rw [Tail.crd, show (((S:ℝ)-T)/400-p/200+((T:ℝ)/400-(s+1)/200))/2 = (S-(2*(p+s)+2))/800 by ring, mul_sub, max4]
      push_cast [trunc]; ring)
  have h2 := top_clip (P := W4+2*T) (M := 4*s+(S-(2*(p+s)+2)))
    (z := Tail.crd (((S:ℝ)-T)/400-(p+1)/200) ((T:ℝ)/400-s/200)) hW (by
      rw [Tail.crd, show (((S:ℝ)-T)/400-(p+1)/200+((T:ℝ)/400-s/200))/2 = (S-(2*(p+s)+2))/800 by ring, mul_sub, max4]
      push_cast [trunc]; ring)
  constructor
  · rw [angle, ← h1.2]; exact down_le hW h1.1
  · rw [angle, ← h2.2]; exact le_up hW h2.1

theorem angle_R (hW : 0 < W4) (p s : ℕ) :
    (down W4 (zRlo T S W4 p s) : ℝ)/4096 ≤ angle (W4/800) (Tail.crd (((s:ℝ)+1)/200-((S:ℝ)-T)/400) ((p:ℝ)/200-T/400)) ∧
    angle (W4/800) (Tail.crd ((s:ℝ)/200-((S:ℝ)-T)/400) (((p:ℝ)+1)/200-T/400)) ≤ (up W4 (zRhi T S W4 p s) : ℝ)/4096 := by
  have h1 := top_clip (P := W4+4*p) (M := 2*T+(2*(p+s)+2-S))
    (z := Tail.crd (((s:ℝ)+1)/200-((S:ℝ)-T)/400) ((p:ℝ)/200-T/400)) hW (by
      rw [Tail.crd, show (((s:ℝ)+1)/200-((S:ℝ)-T)/400+((p:ℝ)/200-T/400))/2 = (2*(p+s)+2-S)/800 by ring, mul_sub, max4]
      push_cast [trunc]; ring)
  have h2 := top_clip (P := W4+(4*p+4)) (M := 2*T+(2*(p+s)+2-S))
    (z := Tail.crd ((s:ℝ)/200-((S:ℝ)-T)/400) (((p:ℝ)+1)/200-T/400)) hW (by
      rw [Tail.crd, show ((s:ℝ)/200-((S:ℝ)-T)/400+(((p:ℝ)+1)/200-T/400))/2 = (2*(p+s)+2-S)/800 by ring, mul_sub, max4]
      push_cast [trunc]; ring)
  constructor
  · rw [angle, ← h1.2]; exact down_le hW h1.1
  · rw [angle, ← h2.2]; exact le_up hW h2.1

end Theory.KitaevCut.Zone
