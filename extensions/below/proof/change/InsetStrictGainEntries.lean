import InsetStrictGainLayout

/-!
# From the per-row integer checks to real branch estimates
-/
set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictGain
open KitaevCheck
open Machine.StrictStorage (eps full)
noncomputable section

structure Inspected (c : Config) (D : Data) : Prop where
  good : c.r.Good
  vectors : c.testVectors D = true
  maps : ∀ k < c.n, c.testMaps D k = true

theorem Inspected.result {c : Config} {D : Data} (h : Inspected c D)
    {n : ℕ} (hn : c.n = n) {U f : C (n+2)} {A B : Fin n → C (n+2)}
    (hi : ∀ j, Near (U j) (c.inCell j))
    (ho : ∀ j, Near (f j) (c.outCell j))
    (ha : ∀ k j, Near (A k j) (c.compA k j))
    (hb : ∀ k j, Near (B k j) (c.compB k j)) :
    Fits n D U f (mirror A) (mirror B) := by
  subst n
  have hv (j : Input c.n) : cell D.U j = c.inCell j ∧ cell D.out j = c.outCell j := by
    have v := every_eq.mp h.vectors _ j.isLt
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using v
  have hu (k : Fin c.n) (j : Input c.n) :
      cell (D.A k) j = c.compA k j ∧ cell (D.B k) j = c.compB k j := by
    have v := every_eq.mp (h.maps k k.isLt) _ j.isLt
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using v
  constructor
  · intro j
    rw [reading,(hv j).1]
    exact hi j
  · intro j
    rw [reading,(hv j).2]
    exact ho j
  · intro j k
    rw [move,reading,(hu k j).1]
    exact ha k j
  · intro j k
    rw [move,reading,(hu k j).2]
    exact hb k j

variable {J : Joint} {x : Exact J.d} {r : Rate}

theorem Aligned.left_s (h : Aligned J x) (hr : r.Good) (i : Fin J.d) :
    Near (r.rad*(eps*(x.b i-x.q i))) (r.first (12766*(J.b i-J.q i))) := by
  apply hr.first_near
  rw [h.b,abs_le]
  have := abs_le.mp (h.q i)
  unfold eps full at *
  push_cast
  constructor <;> linarith

theorem Aligned.left_t (h : Aligned J x) (i : Fin J.d) :
    Near (eps*x.q i) (Rate.last (12766*J.q i)) := by
  apply Rate.last_near
  rw [abs_le]
  have := abs_le.mp (h.q i)
  unfold eps full at *
  push_cast
  constructor <;> linarith

theorem Aligned.right_s (h : Aligned J x) (hr : r.Good) (f : Bool) (i : Fin J.d) :
    Near (r.rad*(eps*(x.p i-x.a i) - x.extra f i))
      (r.first (12766*(J.p i-J.a i) - if f then 200000*J.a i else 0)) := by
  apply hr.first_near
  rw [abs_le]
  have ha := abs_le.mp (h.a i)
  have hp := abs_le.mp (h.p i)
  unfold Exact.extra eps full at *
  cases f <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;>
    constructor <;> linarith

theorem Aligned.right_t (h : Aligned J x) (f : Bool) (i : Fin J.d) :
    Near (-eps*x.p i + x.extra f i)
      (Rate.last (-12766*J.p i + if f then 200000*J.a i else 0)) := by
  apply Rate.last_near
  rw [abs_le]
  have ha := abs_le.mp (h.a i)
  have hp := abs_le.mp (h.p i)
  unfold Exact.extra eps full at *
  cases f <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;>
    constructor <;> linarith

theorem b_output (h : Aligned J x) (k : Fin J.d) :
    Near (x.b k) (J.b k / 2^120) := by
  rw [h.b]
  exact out_near (by norm_num)

theorem b_delay (h : Aligned J x) (hr : r.Good) (k : Fin J.d) :
    Near (-2*r.rad^2*x.b k) (r.delay (J.b k)) := by
  rw [h.b]
  exact hr.delay_near (by norm_num)

theorem u_delay (h : Aligned J x) (hr : r.Good) (k : Fin J.d) :
    Near (-2*r.rad^2*x.u k) (r.delayed (J.u k)) := by
  rw [h.u]
  exact hr.delayed_near _

theorem t_edge (h : Aligned J x) (hr : r.Good) (b : Bool) (i j : Fin J.d) :
    Near (r.rad*x.T b i j) (r.move (J.T b i j)) := by
  rw [h.T]
  exact hr.move_near _

end
end Theory.KitaevCut.Inset.Machine.StrictGain
