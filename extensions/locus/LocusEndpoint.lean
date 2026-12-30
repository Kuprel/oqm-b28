import LocusConvergence

/-!
# The rightmost negative coefficient converges to the first physical zero
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Locus
open Return Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k i j L : ℕ} {x y u v e s t r a b p : ℝ}


def lastIndex (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (Marked n) (size n)

def right (n : ℕ) : ℝ := node (size n) (lastIndex n)

theorem right_marked (hn : 0 < n) : Marked n (lastIndex n) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) (origin hn)

theorem right_mem (hn : 0 < n) : right n ∈ row n := ⟨_,right_marked hn,rfl⟩

theorem node_order (hn : 0 < n) : StrictMono (node (size n)) := by
  intro i j hi
  have h := size_pos hn
  exact (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < size n)).mpr
    (by exact_mod_cast hi)

theorem le_right (hn : 0 < n) (hx : x ∈ row n) : x ≤ right n := by
  classical
  obtain ⟨i,hi,rfl⟩ := hx
  exact (node_order hn).monotone (Nat.le_findGreatest (mark_lt hn hi).le hi)

theorem last_zero
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p) :
    IsGreatest zeroSet (coordinate p) := by
  have hm := coordinate_mem hp.1.1
  refine ⟨⟨hm,by rw [of_coordinate hp.1.1]; exact hp.1.2⟩,?_⟩
  intro x hx
  by_contra! h
  have he := physical_decreasing hm hx.1 h
  rw [of_coordinate hp.1.1] at he
  exact he.not_ge (hp.2 ⟨physical_mem hx.1,hx.2⟩)

theorem right_limit
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p) :
    Tendsto right atTop (𝓝 (coordinate p)) := by
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨k,hk⟩ := convergence he
  refine ⟨k+1,fun n hn => ?_⟩
  have hn₀ : 0 < n := by omega
  obtain ⟨h₁,h₂⟩ := hk n (by omega)
  obtain ⟨x,hx,hx'⟩ := h₁ _ (last_zero hp).1
  obtain ⟨y,hy,hy'⟩ := h₂ _ (right_mem hn₀)
  rw [Real.dist_eq,abs_lt]
  constructor
  · linarith only [(abs_lt.mp hx').2,le_right hn₀ hx]
  · linarith only [(abs_lt.mp hy').2,(last_zero hp).2 hy]

theorem endpoint_limit
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p) :
    Tendsto (fun n => physical (right n)) atTop (𝓝 p) := by
  have hc : ContinuousAt physical (coordinate p) := by
    have hh := (coordinate_mem hp.1.1).1
    unfold physical
    fun_prop (disch := positivity)
  have he := hc.tendsto.comp (right_limit hp)
  rw [of_coordinate hp.1.1] at he
  exact he

end
end Theory.KitaevCut.Locus
