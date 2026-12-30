import InsetArchCore

/-!
# Accuracy of the two augmented quadratic forms
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Arch
open Board Metal Ends Ends.Line Matrix
noncomputable section

def slack : ℝ := (7/8)/2^148
variable (x : Arch)
def Z := (Low.withZ x.a.s x.z).weighted x.n
def beta : ℝ := (x.weight:ℝ)/1000
def firstCost := x.model.side.primary x.Z x.beta (9/1000)
def lastCost := x.model.side.secondary x.beta
def cost := if x.a.left then x.firstCost else x.lastCost

variable {x} {w : Storage}

theorem Ready.firstCost (h : x.Ready) (hl : x.a.left = true) :
    Near x.big x.big x.leftCharge (scale*1000) x.firstCost slack := by
  have c : Near x.big x.big x.core scale (twiceSum (x.model.side.raw true))
      (1/2^149 + 1/2^220) := by rw [← hl]; exact h.core
  have hq := x.small.loc_low x.aux x.a.left
  have hn : 0 < (1000:ℕ) := by decide
  have hz := h.Z.place hq hq le_rfl
  have he := (((c.smul 500 hn).add (h.delta.smul 4000 hn)).sub
    (hz.smul x.weight hn)).sub (h.dot.smul 9 hn)
  have h1 : ((500:ℤ):ℝ)/(1000:ℕ) = (2:ℝ)⁻¹ := by norm_num
  have h2 : ((4000:ℤ):ℝ)/(1000:ℕ) = 4 := by norm_num
  have h3 : ((x.weight:ℤ):ℝ)/(1000:ℕ) = x.beta := by simp [beta]
  have h4 : ((9:ℤ):ℝ)/(1000:ℕ) = 9/1000 := by norm_num
  rw [h1,h2,h3,h4] at he
  exact he.widen (b := slack) (by norm_num [slack])

theorem beta_half (hw : 290 ≤ x.weight) :
    ((500:ℤ):ℝ)/x.weight = x.beta⁻¹*(2:ℝ)⁻¹ := by
  have hx : (0:ℝ) < x.weight := by exact_mod_cast (show 0 < x.weight by omega)
  simp only [beta,Int.cast_ofNat]
  field_simp
  ring

theorem last_loss {n : ℕ} (hn : 290 ≤ n) :
    |((500:ℤ):ℝ)/n| * (1/2^149 + 1/2^220) ≤ slack := by
  rw [abs_of_nonneg (by positivity)]
  have hs : (290:ℝ) ≤ n := by exact_mod_cast hn
  exact le_trans (b := (500:ℝ)/290 * (1/2^149 + 1/2^220))
    (by push_cast; gcongr) (by norm_num [slack])

theorem Ready.lastCost (h : x.Ready) (hl : x.a.left = false) (hw : 290 ≤ x.weight) :
    Near x.big x.big x.rightCharge (scale*x.weight) x.lastCost slack := by
  have c : Near x.big x.big x.core scale (twiceSum (x.model.side.raw false))
      (1/2^149 + 1/2^220) := by rw [← hl]; exact h.core
  have hq := x.small.loc_low x.aux x.a.left
  have hn : 0 < x.weight := by omega
  have hz := h.low.weight.place hq hq le_rfl
  have hc := (c.smul 500 hn).widen (last_loss hw)
  rw [beta_half hw,← smul_smul] at hc
  have he := (hz.promote hn).add hc
  rw [zero_add] at he
  exact he

theorem Ready.charge (h : x.Ready) (hw : 290 ≤ x.weight) :
    Near x.big x.big x.charge (scale*x.den) x.cost slack := by
  unfold Arch.charge den cost
  by_cases hl : x.a.left = true
  · rw [ite_eq_left hl,ite_eq_left hl,ite_eq_left hl]
    exact h.firstCost hl
  · rw [ite_eq_right hl,ite_eq_right hl,ite_eq_right hl]
    exact h.lastCost (by simp [hl]) hw

theorem ready_loss {n : ℕ} (hn : 0 < n) :
    slack + ((2^54:ℕ):ℝ)/((scale:ℝ)*n) ≤ Storage.tiny := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact le_trans (b := slack + ((2^54:ℕ):ℝ)/((scale:ℝ)*1))
    (by gcongr; norm_num [scale]) (by norm_num [scale,slack,Storage.tiny])

theorem Ready.cost (h : x.Ready) (g : x.Checked w) (hw : w.Checked x.dim) :
    Near x.big x.big (w.cost x.dim) scale x.cost Storage.tiny := by
  have hd : 0 < x.den := by
    have := g.bounds.1.2
    unfold den
    split <;> omega
  exact ((h.charge g.bounds.1.2).snap_to hw.fk scale_pos hd
    (by decide : 0 < 2^54) (by decide) g.bounds.1.1.2 g.costs).widen (ready_loss hd)

theorem Ready.rep (h : x.Ready) (g : x.Checked w) (hw : w.Checked x.dim) :
    w.Represents x.big x.model.system x.cost Storage.tiny :=
  ⟨h.port g hw,h.cost g hw⟩

end
end Theory.KitaevCut.Inset.Machine.Iron.Arch
