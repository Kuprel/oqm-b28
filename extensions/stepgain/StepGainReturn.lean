import StepGainWindow

/-!
# What a return to zero would require on arbitrarily small parameter intervals
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.StepGain
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Splice Boundary Propagation
open scoped Topology Real
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {ε : ℝ} (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
include hp

theorem close_roots (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) (he : 0 < ε) :
    ∃ n a b, 0 < a ∧ (D a n).det = 0 ∧ b ∈ Ioo a (a+ε) ∧ bulk b = 0 ∧
      ∀ᶠ N in atTop, ∃ y ∈ Ioo a b, (D y N).det = 0 := by
  obtain ⟨N,z,h⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr hfail)
  obtain ⟨b,hb,_,lim,top,zero⟩ := h.endpoint
  obtain ⟨j,hj⟩ := ((tendsto_order.mp lim).1 (b-ε) (by linarith)).exists
  refine ⟨N+j,z j,b,(h.root j).1,(h.root j).2,⟨top j,by linarith only [hj]⟩,
    zero b ⟨le_rfl,hb.2⟩,?_⟩
  filter_upwards [eventually_ge_atTop (N+(j+1))] with M hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ M by omega)
  exact ⟨z k,⟨h.grows (by omega : j < k),top k⟩,(h.root k).2⟩

theorem positive_right (ok : ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0)
    (ha : 0 < a) (hr : (D a n).det = 0) (hab : a < b) : 0 < bulk b := by
  have hl := (single_iff_limits hp).mp ok
  have ht := (rootLimit_lt n).trans_le ((firstRoot_least n).2 ⟨ha,hr⟩)
  apply (Propagation.nonnegative (ha.trans hab)).lt_of_ne
  intro hz
  exact (ht.trans hab).not_ge ((le_lastLimit_of_zero (ha.trans hab) hz.symm).trans hl.ge)

theorem moving (hfail : ¬ ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0) (he : 0 < ε) :
    ∃ n a, 0 < a ∧ (D a n).det = 0 ∧ ∃ C > 0,
      ∀ᶠ N in atTop, ∃ b ∈ Ioo a (a+ε), (D b N).det = 0 ∧
        ∀ K ≥ 0, score a b K N ≤ K * C := by
  obtain ⟨n,a,x,ha,hr,hx,_,h⟩ := close_roots hp hfail he
  obtain ⟨C,hC,hb⟩ := score_budget ha hr
  refine ⟨n,a,ha,hr,C,hC,?_⟩
  filter_upwards [h] with N hN
  obtain ⟨b,hbt,hy⟩ := hN
  exact ⟨b,⟨hbt.1,hbt.2.trans hx.2⟩,hy,hb N b hbt.1.le hy⟩

end
end Theory.KitaevCut.StepGain
