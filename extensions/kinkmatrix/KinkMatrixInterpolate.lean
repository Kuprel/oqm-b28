import KinkMatrixData

/-!
# Recover a positive form between adjacent nodes
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkMatrix
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
variable {k l d : ℕ} {b c : ℤ}

def atPoint (s t : ℝ) (A B : ZM n m) (x : V m) :=
  s • put A x + t • put B x

def value (s t : ℝ) (Q R : ZM n n) (x : V n) :=
  s * bil x Q x + t * bil x R x

theorem value_nn {A B : ZM n n} (hA : nn A = true) (hB : nn B = true)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : ∀ i, 0 ≤ v i) : 0 ≤ value s t A B v :=
  add_nonneg (mul_nonneg hs (bil_nn hA hx hx)) (mul_nonneg ht (bil_nn hB hx hx))

def target (s t : ℝ) (b : ℤ) (T : ZM n n) (A B : Node n k) (x : V n) : ℝ :=
  (weight:ℝ) * bil x T x +
  b * value s t A.form B.form (atPoint s t A.src B.src x) -
  8 * value s t A.form B.form (atPoint s t A.dst B.dst x)

theorem interpolate (A B : Node n k) (b : ℤ) (T : ZM n n) (x : V n)
    (h : s+t = 1) :
    target s t b T A B x - 8 * value s t A.mult B.mult (atPoint s t A.test B.test x) =
      s^3 * bil x (triple b T A A A) x +
      s^2*t * bil x (mixed b T A B) x +
      s*t^2 * bil x (mixed b T B A) x +
      t^3 * bil x (triple b T B B B) x := by
  have hx : (weight:ℝ) * bil x T x = (s+t)^3 * ((weight:ℝ) * bil x T x) := by
    rw [h,one_pow,one_mul]
  rw [target,hx]
  simp only [mixed,triple,p_plus,p_sub,p_scale,Int.cast_ofNat,compress,value,atPoint,distrib]
  ring

theorem cubic {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s+t = 1) :
    0 < s^3*a + s^2*t*b + s*t^2*c + t^3*d := by
  have hp : 0 < s ∨ 0 < t := by by_contra! hn;linarith
  rcases hp with hp|hp <;> positivity

theorem benefit {A B : Node n k} {T : ZM n n} (h : Valid b T A B)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t = 1) (x : V n) (hx : ∃ i, 0 < x i)
    (hw : ∀ i, 0 ≤ atPoint s t A.test B.test x i) : 0 < target s t b T A B x := by
  obtain ⟨ha,hb,hm⟩ := h
  obtain ⟨p,q,r,d⟩ := hm x hx
  have hp := cubic p q r d hs ht he
  rw [← interpolate _ _ _ _ _ he] at hp
  exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (value_nn ha hb hs ht hw)).trans_lt
    (sub_pos.mp hp)

end
end Theory.KitaevCut.KinkMatrix
