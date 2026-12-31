import CrowdingSlope

/-!
# Growing thresholds on an interval that may depend on the cut
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Crowding
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

def Often (n m : ℕ) (x r : ℝ) : Prop :=
  ∃ p q, x ≤ p ∧ p < q ∧ q ≤ r ∧
    ∀ t ∈ Ioo p q, ∀ᶠ k in atTop, (allowance m n:ℝ)+1 < excess n k t

theorem intervals (hs : Stretch y r) (hw : w < r) (m : ℕ) :
    ∀ᶠ n in atTop, Often n m w r := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M : ℝ := 4*(m:ℝ)/Real.log 2 + 1
  obtain ⟨x,hx,hx',hr,hf,hcost⟩ := window hs (by unfold M; positivity : 0 ≤ M) hw
  obtain ⟨hy,_,hr',hz,_⟩ := hs
  have hx₀ := (rootLimit_mem.1.trans_lt hy).trans hx'
  have hr₁ : r ≤ 1 := (hr'.trans (lastLimit_lt 0).le).trans
    (root_bounds (lastRoot_greatest 0).1.1 (lastRoot_greatest 0).1.2).2
  obtain ⟨c,hc,hpos⟩ := positive_cost hx₀ hf
  filter_upwards [hpos,eventually_ge_atTop 80,
    (exponent (show 4 ≤ 4 by norm_num)).eventually
      (eventually_ge_atTop (max (-Real.log c) 1))] with n hn h80 hg
  obtain ⟨h1,h2⟩ := max_le_iff.mp hg
  let g := Real.log ((n:ℝ)+1)/(4:ℕ)
  have h9 := scale_power (show 4 ≤ 4 by norm_num) h80
  have he := height_gap (hx₀.trans hr) hz hc hn h1 h9
  have hd : (allowance m n:ℝ)+1 ≤ M*g := by
    rw [show M*g = ((4:ℕ)*(m:ℝ)/Real.log 2)*g+g by unfold M; push_cast;ring]
    exact add_le_add (power_allowance (show 4 ≤ 4 by norm_num) m n) h2
  have hlt := (hcost _ _ (by positivity) h2 hd).trans_lt
    ((half_lt_self (show 0 < g from zero_lt_one.trans_le h2)).trans_le he)
  obtain ⟨b,c',hb,hbc,hc',h⟩ := subinterval (by omega : 0 < n) hx₀ hr hr₁
    (floor_large h9) (by positivity) hlt
  exact ⟨b,c',hx.le.trans hb,hbc,hc',h⟩

end
end Theory.KitaevCut.Crowding
