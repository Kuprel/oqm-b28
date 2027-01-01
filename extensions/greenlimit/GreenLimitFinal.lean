import GreenLimitSeparate

/-!
# A size obstruction to uniform Green matrix order
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Theory.KitaevPauli.Ring.GreenLimit
open KitaevCut UnsolvedTargets ConeLimit Single
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Filter
open scoped Fin.CommRing ComplexOrder Topology MatrixOrder
noncomputable section

variable {n N : ℕ} {a b c t α β : ℝ}
variable {u v w : Green.Vec n} {P G H : Green.Mat n}

theorem excludes (hn : 10^130 ≤ n+3) (hp : Green.Source P)
    (hg : Green.Resolvent (9/20) P G) (hh : Green.Resolvent (5/11) P H)
    (ht : t ∈ Icc (0:ℝ) 1.0055) : ¬ Green.Dominates G H t := by
  intro hd
  obtain ⟨c,hc,he⟩ := source_product hp hg hh
  have l := lower_response hn (response_ok c G) (response_equation hp hg hc he)
  have r := upper_response hn (response_equation hp hh hc he)
  have e := response_order hc hd
  have f := e.trans (mul_le_mul_of_nonneg_left r.le ht.1)
  have p := product_pos n
  have g := f.trans (mul_le_mul_of_nonneg_right ht.2 (by positivity))
  linarith only [l,g,p]

theorem not_along (ht : t ∈ Icc (0:ℝ) 1.0055) :
    ¬ Green.Along (9/20) (5/11) t := by
  intro h
  obtain ⟨n,hn,P,G,H,hp,hg,hh,hd⟩ := h (10^130)
  exact excludes (hn.trans (Nat.le_add_right n 3)) hp hg hh ht hd

theorem bounded : ¬ Green.Unbounded := by
  intro h
  apply not_along (t := 1) (by constructor <;> norm_num)
  exact h.along (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)

end
end Theory.KitaevPauli.Ring.GreenLimit
