import ZoomDecay

/-!
# Two distinct tilted bounds force a nearby increase at all long lengths
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Zoom
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open Real

theorem long_left {x : Vec n} (ht : 0 < t) (hx : Good (D t n) x s) (hs : 0 < s)
    (hg : GoodTilt n a h t s) :
    ∀ᶠ k in atTop, 0 < signal t (vector t n (2*k)) - (t*exp h) * fee n (2*k) a h t := by
  have he := (signal_limit ht hx).sub ((decay ht hg).const_mul (t*exp h))
  rw [mul_zero,sub_zero] at he
  have hi := mul_pos (pow_pos (free_pos ht hx) 2) (mul_pos hs (flipped_pos ht hx))
  filter_upwards [he.eventually (Ioi_mem_nhds hi)] with k hk
  refine pos_of_mul_pos_right (a:=((1+radius n t s)⁻¹ ^ (2*k))^2) ?_ (sq_nonneg _)
  rw [mul_sub,mul_left_comm _ (t*exp h)]
  exact hk

theorem long_right {x : Vec n} (ht : 0 < t) (hx : Good (D t n) x s) (hs : s < 0)
    (hg : GoodTilt n b h t s) :
    ∀ᶠ k in atTop, signal t (vector t n (2*k)) + fee n (2*k) b h t < 0 := by
  have he := (signal_limit ht hx).add (decay ht hg)
  rw [add_zero] at he
  have hi := mul_neg_of_pos_of_neg (pow_pos (free_pos ht hx) 2)
    (mul_neg_of_neg_of_pos hs (flipped_pos ht hx))
  filter_upwards [he.eventually (Iio_mem_nhds hi)] with k hk
  refine neg_of_mul_neg_right (a:=((1+radius n t s)⁻¹ ^ (2*k))^2) ?_ (sq_nonneg _)
  rw [mul_add]
  exact hk

theorem over_length {x y : Vec n} {u v : ℝ}
    (ht : 0 < t) (hr : t < r)
    (hx : Good (D t n) x s) (hs : 0 < s) (hy : Good (D r n) y c) (hc : c < 0)
    (hu : u < 0) (hv : 0 < v)
    (ha : GoodTilt n a u t s) (hb : GoodTilt n b v r c) :
    ∀ᶠ k in atTop, Clash n (2*k) a b := by
  filter_upwards [long_left ht hx hs ha,long_right (ht.trans hr) hy hc hb] with k h g
  exact detect ht hr hu hv h g

end
end Theory.KitaevCut.Zoom
