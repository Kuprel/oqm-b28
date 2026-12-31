import SlideOpposite

/-!
# Sharp relations between the ratios on opposite sides
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Slide
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix Walsh
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def rel (i : ℕ) (u : Vec n) (v : Vec (n+1)) := stepAt i u v / baseAt i u v
def mass (i : ℕ) (u : Vec n) (v : Vec (n+1)) := fee i u v / baseAt i u v

variable {u : Vec n} {v : Vec (n+1)}

theorem complement (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) :
    Real.sqrt 2 * stepAt (n-i) u v = baseAt i u v - stepAt i u v := by
  have e := opposite hi ht hr hu hv
  rw [← sub_eq_iff_eq_add'] at e
  rw [← e,mul_sub,← mul_assoc,Real.mul_self_sqrt (by norm_num),opposite_rev hi ht hr hu hv]
  ring

theorem rel_pos (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) :
    0 < rel i u v :=
  div_pos (step_pos hi ht hr hu hv) (base_pos hi ht hr hu hv)

theorem rel_lt (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) :
    rel i u v < 1 := by
  rw [rel,div_lt_one (base_pos hi ht hr hu hv)]
  apply sub_pos.mp
  rw [← complement hi ht hr hu hv]
  exact mul_pos (by positivity) (step_pos (Nat.sub_le n i) ht hr hu hv)

theorem reflect_rel (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) :
    (1+rel i u v)*(1+rel (n-i) u v) = 2 := by
  have f (j : ℕ) (hj : j ≤ n) :
      1+rel j u v = Real.sqrt 2 * baseAt (n-j) u v / baseAt j u v := by
    rw [opposite_rev hj ht hr hu hv,add_div,div_self (base_pos hj ht hr hu hv).ne',rel]
  rw [f i hi,f _ (Nat.sub_le n i),Nat.sub_sub_self hi]
  have e := base_pos hi ht hr hu hv
  have d := base_pos (Nat.sub_le n i) ht hr hu hv
  field_simp
  norm_num

theorem center_rel (hi : i+i = n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) :
    rel i u v = Real.sqrt 2 - 1 := by
  have hl : i ≤ n := by omega
  have h := opposite hl ht hr hu hv
  rw [show n-i=i by omega] at h
  rw [rel,div_eq_iff (base_pos hl ht hr hu hv).ne']
  linarith only [h]

theorem mass_nonneg (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u s) (hv : Good (D r (n+1)) v a) :
    0 ≤ mass i u v :=
  div_nonneg (fee_nonneg hi hu hv) (base_pos hi ht hr hu hv).le

theorem balance (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    |r - 2*rel i u v + 2*mass i u v| ≤ |r-t| * ((n:ℝ)+1) := by
  have he : r - 2*rel i u v + 2*mass i u v = diff r i u v / baseAt i u v := by
    rw [diff,add_div,sub_div,mul_div_cancel_right₀ _ (base_pos hi ht hr hu hv).ne',
      mul_div_assoc,mul_div_assoc,rel,mass]
  rw [he,abs_div,abs_of_pos (base_pos hi ht hr hu hv),div_le_iff₀ (base_pos hi ht hr hu hv)]
  exact mixed_bound hi ht hr hu hv

end
end Theory.KitaevCut.Slide
