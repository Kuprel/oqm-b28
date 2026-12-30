import RenewalThirdsUniform

/-!
# Applying the faster change of radius to two form estimates

The two inverse bounds can be equal. The product bounds can come
from the storage proof via Stretch.split or from a separate estimate.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Thirds
open KitaevLimit Galerkin Set
noncomputable section

structure Budget (e R : ℝ) (a b : Row) (M N B : ℝ) : Prop where
  pos : 0 < e
  small : e ≤ 1
  lower : Ready a M
  upper : Ready b N
  bottom : 0 ≤ N
  order : N ≤ M
  one : 1 ≤ M
  run : 1 ≤ B
  start : M*N*B*32*R ≤ 0.25

variable {e R M N B : ℝ} {a b : Row}

theorem Budget.at_forms (s : Budget e R a b M N B)
    (h : Forms e R a b) (hs : Newton.SplitBounds e B) : HasSolution e := by
  have he : e ∈ Icc (0:ℝ) 1 := ⟨s.pos.le,s.small⟩
  obtain ⟨V,hp,h0,hv,hr,ha,hb,hu⟩ := h.witness he s.lower s.upper
  exact Newton.Thirds.solve ⟨V,hp,h0,hv,hr,ha,hb,hu,hs⟩
    s.one s.bottom s.order s.run s.start

theorem Budget.solution (s : Budget e R a b M N B)
    (h : Tree.Single e R a b) (hs : Newton.SplitBounds e B) : HasSolution e :=
  s.at_forms (h.transfer ⟨s.pos.le,s.small⟩).machine.forms hs

theorem Budget.zero (s : Budget e R a b M N B)
    (h : Tree.Single e R a b) (hs : Newton.SplitBounds e B) : bulk e = 0 := by
  have hp := s.pos
  have ha : 0 < 2+e := by positivity
  apply zero_of_solution hp (by positivity) _ _ (s.solution h hs)
  · exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · field_simp
    ring

theorem Budget.cuts (s : Budget e R a b M N B)
    (h : Tree.Single e R a b) (hs : Newton.SplitBounds e B) (n : ℕ) :
    NegativeAt e n ∧ (D e n).det ≠ 0 := by
  have h' := negative_of_zero s.pos (s.zero h hs) n
  exact ⟨h',h'.regular⟩

theorem Budget.largest (s : Budget e R a b M N B)
    (h : Tree.Single e R a b) (hs : Newton.SplitBounds e B) (n : ℕ) :
    e ≤ lastLimit ∧ e < lastRoot n := by
  have h' := le_lastLimit_of_zero s.pos (s.zero h hs)
  exact ⟨h',h'.trans_lt (lastLimit_lt n)⟩

end
end Theory.KitaevCut.Renewal.Thirds
