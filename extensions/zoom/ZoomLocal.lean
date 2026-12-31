import ZoomLengths

/-!
# Arbitrarily narrow windows forced by a return to positive density
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Zoom
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def Persistent (a b : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ᶠ k in atTop, Clash n (2*k) a b

def Center (r : ℝ) : Prop :=
  ∀ a b : ℝ, a < rate r → rate r < b → Persistent a b

theorem concentrate {z₀ : ℕ → ℝ} (hz : Chain N lastLimit z₀)
    (ht : Tendsto z₀ atTop (𝓝 r)) (hr : 0 < r)
    (hb : r ≤ lastLimit) (hbelow : ∀ j, z₀ j < r) : Center r := by
  intro a b ha hb'
  obtain ⟨u,hu,he⟩ := left hr ha
  obtain ⟨v,hv,hf⟩ := right hr hb'
  have hw : Tendsto (fun j => N+j+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun j : ℕ => j) (by intro j;omega) tendsto_id
  have hl := large hw ht he
  have hk := large hw (tendsto_const_nhds (x:=r)) hf
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hl.and hk)
  filter_upwards [eventually_ge_atTop (N+1+M)] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show N+1 ≤ n by omega)
  rw [show N+1+j = N+j+1 by omega]
  obtain ⟨hl,hk⟩ := hM j (by omega)
  obtain ⟨hp,hd⟩ := hz.root j
  have g := site hp (N+j+1)
  obtain ⟨x,s,hx⟩ := exists_good g.dsym g.neg g.conn
  obtain ⟨hs,hw⟩ := bounded_step hp hd hx
  have hh := (hz.falls (j+1)).right r ⟨hbelow _,hb⟩
  rw [← Nat.add_assoc] at hh
  obtain ⟨y,c,hy,hc⟩ := hh
  exact over_length hp (hbelow _) hx hs hy hc hu hv (hl s hw) (hk c (bounded_negative hr hy hc))

theorem exists_center (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ r, rootLimit < r ∧ r ≤ lastLimit ∧ Transition r ∧ Center r := by
  obtain ⟨N,z,hz⟩ := not_not.mp (mt (single_iff_no_chain hp).mpr h)
  obtain ⟨r,hb,hr,ht,hl⟩ := hz.limit
  have he := (hl 0).1.trans (hl 0).2
  exact ⟨r,he,hb,hr,concentrate hz ht ((hz.falls 0).pos.trans (hl 0).2) hb
    (fun j => (hl j).2)⟩

end
end Theory.KitaevCut.Zoom
