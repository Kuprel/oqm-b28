import ReturnPolynomial

/-!
# Signs of the scalar integer test
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Return
open Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k : ℕ} {e s t r a b p : ℝ}


open InverseMoment

theorem witness_nonpos (t : ℝ) (n : ℕ) : evaluate t (witness n) ≤ 0 ↔ Passed t n := by
  rw [eval_witness,sub_nonpos]
  rfl

theorem zero_iff_negative (ht : 0 < t) :
    bulk t = 0 ↔ ∀ n : ℕ, 0 < n → evaluate t (witness n) < 0 := by
  constructor
  · intro hb n hn
    rw [eval_witness,sub_neg]
    exact strict_zero ht hb hn
  · intro h
    apply zero_of_frequent ht
    intro k
    exact ⟨k+1,by omega,(witness_nonpos _ _).mp (h _ (by omega)).le⟩

theorem eventual_positive (ht : 0 < t) (hb : 0 < bulk t) :
    ∃ k : ℕ, ∀ n ≥ k, 0 < evaluate t (witness n) := by
  by_contra! h
  exact hb.ne' (zero_of_frequent ht fun k => by
    obtain ⟨n,hn,hp⟩ := h k
    exact ⟨n,hn,(witness_nonpos _ _).mp hp⟩)

theorem sign_reversal
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < 1 ∧ ∃ k : ℕ, ∀ n ≥ k,
      0 < evaluate x (witness n) ∧ evaluate y (witness n) < 0 := by
  obtain ⟨x,hx,hpos,_⟩ := third_root hp h
  have ht := rootLimit_mem.1.trans_lt hx.1
  obtain ⟨k,hk⟩ := eventual_positive ht hpos
  refine ⟨x,lastLimit,ht,hx.2,last_lt_one,k+1,fun n hn => ?_⟩
  exact ⟨hk n (by omega),(zero_iff_negative (ht.trans hx.2)).mp lastLimit_zero n (by omega)⟩

theorem single_of_split
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ k : ℕ, ∃ n ≥ k, Split (witness n)) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  by_contra fail
  obtain ⟨x,y,hx,hxy,_,k,hk⟩ := sign_reversal hp fail
  obtain ⟨n,hn,hs⟩ := h k
  exact (hk n hn).2.not_ge (split_order hs hx hxy.le (hk n hn).1.le)

end
end Theory.KitaevCut.Return
