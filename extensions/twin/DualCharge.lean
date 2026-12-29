import DualSum

/-! Charge the run where a flip changes the count, and return the two-site term at the next level. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Window.Dual
open Finset
noncomputable section

def bill (e : ℝ) (V : Mat) (n i r : ℕ) (φ : ℕ → ℝ) : ℝ :=
  runN (1+e) n (i+1) r φ - Q n i 3 (reward e V) (gated i r φ)

def channel (T V : Mat) (r kr : ℕ) (e dν : ℝ) (k : ℕ) : Mat := fun x y =>
  atLevel kr k (fun x y => dν * fullM r x y - T x y) x y +
  atLevel (kr+1) k (rgt (r+3) (mask (reward e V))) x y

theorem payoff {e dν : ℝ} (he : 0 < e) (hd : 0 ≤ dν) {n o r h K kr nr : ℕ}
    (hn : o+nr+r+3 ≤ n) (hw : h+kr = r+1) (hi : 1 ≤ kr) (hk : kr+1 ≤ K)
    {T : Mat} (ht : ∀ x < 2^(r+3), ∀ y < 2^(r+3), touch (1+e) r x y ≤ T x y)
    (V : Mat) {φ : ℕ → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    ∑ m ∈ Icc 1 (kr+1+nr), levels n o h K (channel T V r kr e dν) m φ ≤
      dν * ∑ x ∈ range (2^n), φ x^2 +
        (dν * ∑ j ∈ range nr, ∑ x ∈ range (2^n), emp (o+3+j) r x * φ x^2 -
        ∑ j ∈ range nr, bill e V n (o+j) r φ) := by
  unfold channel
  rw [two_sum hi hk, show h+kr+2 = r+3 by omega, show h+kr+3 = r+4 by omega]
  refine add_le_add (initial he hd (by omega) ht hφ) ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  have hj := mem_range.1 hj
  have h1 : o+1+j+(r+3) ≤ n := by omega
  have hb := Q_mono (n := n) (lo := o+1+j) ht hφ
  rw [Q_touch h1] at hb
  rw [Q_sub (M := fun x y => dν * fullM r x y), Q_smul, Q_fullM h1, Q_guarded (by omega),
    bill, show o+1+j+2 = o+3+j by omega, show o+j+1 = o+1+j by omega]
  linarith

end
end Theory.KitaevCut.Window.Dual
