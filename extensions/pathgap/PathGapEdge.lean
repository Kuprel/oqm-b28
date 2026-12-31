import PathGapLimit

/-!
# Recovering the first zero from the largest selected index

All finite inputs are natural numbers. Monotonicity of the finite
approximants is unnecessary.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Theory.KitaevPauli.Ring.PathGap
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Real
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l rN : ℕ} {a b r s t c d p K x y z ε α β : ℝ}

open Filter

def indices (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (steps n+1)).filter (Selected n)

theorem in_indices : i ∈ indices n ↔ Selected n i := by
  classical
  simp only [indices,Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le h.1,h⟩⟩

theorem indices_nonempty (n : ℕ) : (indices n).Nonempty :=
  ⟨0,in_indices.mpr (zero_selected n)⟩

def lastIndex (n : ℕ) := (indices n).max' (indices_nonempty n)

def leftEnd (n : ℕ) := center n (lastIndex n)

theorem last_selected (n : ℕ) : Selected n (lastIndex n) :=
  in_indices.mp (Finset.max'_mem (indices n) (indices_nonempty n))

theorem Selected.le_last (hj : Selected n j) : j ≤ lastIndex n :=
  Finset.le_max' (indices n) j (in_indices.mpr hj)

theorem Selected.left (hj : Selected n j) : leftEnd n ≤ center n j :=
  (center_order n).antitone hj.le_last

theorem leftEnd_formula (n : ℕ) :
    leftEnd n = 1/2 - (lastIndex n:ℝ) / (4 * (steps n:ℝ)) := by
  have hd := distance_id (j := lastIndex n) n (Nat.zero_le _)
  rw [center_zero,Nat.sub_zero] at hd
  unfold leftEnd
  linarith only [hd]

theorem FirstZero.tendsto_left (hp : FirstZero p) (hpos : 0 < p) :
    Tendsto leftEnd atTop (nhds p) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨m,hm⟩ := hp.lower he
  obtain ⟨k,hk⟩ := eventually_near (show p ∈ Ioc (0:ℝ) (1/2) from ⟨hpos,hp.1.1.2⟩)
    hp.1.2 he
  refine ⟨max m k,fun n hn => ?_⟩
  obtain ⟨j,hj,hc⟩ := hk n ((le_max_right _ _).trans hn)
  have hx := hm n ((le_max_left _ _).trans hn) _ (last_selected n)
  rw [Real.dist_eq,abs_lt]
  change p-ε < leftEnd n at hx
  constructor <;> linarith only [hx,hj.left,(abs_lt.mp hc).1]

theorem FirstZero.tendsto_ratio (hp : FirstZero p) (hpos : 0 < p) :
    Tendsto (fun n => (lastIndex n:ℝ)/(steps n:ℝ)) atTop (nhds (2-4*p)) := by
  have h := (tendsto_const_nhds (x := (2:ℝ)) (f := atTop (α := ℕ))).sub
    ((tendsto_const_nhds (x := (4:ℝ))).mul (hp.tendsto_left hpos))
  refine h.congr' (Eventually.of_forall fun n => ?_)
  rw [leftEnd_formula]
  have ht : (0:ℝ) < steps n := by unfold steps; positivity
  field_simp
  ring

end
end Theory.KitaevPauli.Ring.PathGap
