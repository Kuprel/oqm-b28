import OddsShift

/-!
# A signed crossing on the segment joining two radii
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Odds
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay Saddle Band Moving
open scoped Real
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y w d M θ : ℝ} {l : ℕ}
variable {T : ℕ → ℝ} {L : ℕ → ℕ}

theorem negative (ht : 0 < t) (hz : bulk t = 0) (n : ℕ) :
    signed n t < 0 := by
  obtain ⟨v,s,hv,hs⟩ := negative_of_zero ht hz n
  exact (eig_unique (site ht n).dsym (mode_pos ht n) hv.nonneg hv.ne
    (mode_good ht n).eig hv.eig).trans_lt hs

theorem cont (hn : 0 < n) (ha : 0 < a) (b : ℝ) :
    ContinuousOn (signed n) (Icc a b) := by
  have hc : ContinuousOn (mode n) (Icc a b) :=
    fun _ h => (mode_cont hn (ha.trans_le h.1)).continuousWithinAt
  have hf : Continuous (fun v : ℝ × Vec n => v.2 ⬝ᵥ (D v.1 n *ᵥ v.2)) :=
    continuous_snd.dotProduct (((continuous_signed n).comp continuous_fst).matrix_mulVec continuous_snd)
  have hh := hf.comp_continuousOn (continuousOn_id.prodMk hc)
  exact hh.congr (fun _ h => (mode_good (ha.trans_le h.1) n).value.symm)

theorem cross (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hs : signed n a ≤ 0) (hr : 0 ≤ signed n b) :
    ∃ y, 0 < y ∧ signed n y = 0 ∧
      (a ≤ y ∧ y ≤ b ∨ b ≤ y ∧ y ≤ a) := by
  rcases le_total a b with h|h
  · obtain ⟨y,hy,he⟩ := intermediate_value_Icc h (cont hn ha b)
      (show (0:ℝ) ∈ Icc (signed n a) (signed n b) from ⟨hs,hr⟩)
    exact ⟨y,ha.trans_le hy.1,he,Or.inl hy⟩
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' h (cont hn hb a)
    (show (0:ℝ) ∈ Icc (signed n a) (signed n b) from ⟨hs,hr⟩)
  exact ⟨y,hb.trans_le hy.1,he,Or.inr hy⟩

theorem small (hn : 0 < n) (hx : x ∈ target) (ht : radiusAt n x ≤ 1/4)
    (hz : bulk (reference x) = 0) :
    chosen n x ≤ 4/3 * (1/Turn.weight n) := by
  have hw := weight_pos n
  have ha := (radius_at hn (interior hx)).1
  have hb := ref_pos hx
  rcases le_total (chosen n x) 0 with h|h
  · exact h.trans (by positivity)
  obtain ⟨y,hy,he,hb'⟩ := cross hn hb ha (negative hb hz n).le h
  have hd : |y-radiusAt n x| ≤ |radiusAt n x-reference x| := by
    rcases hb' with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact abs_le.mpr ⟨by linarith [le_abs_self (radiusAt n x-reference x)],
        by linarith [abs_nonneg (radiusAt n x-reference x)]⟩
    exact abs_le.mpr ⟨by linarith [abs_nonneg (radiusAt n x-reference x)],
      by linarith [neg_le_abs (radiusAt n x-reference x)]⟩
  have hu := compare ha hy n
  rw [he,abs_zero,zero_add] at hu
  have he' := hu.trans ((mul_le_mul_of_nonneg_left hd hw.le).trans (shift hn hx ht))
  change |chosen n x| ≤ _ at he'
  rw [abs_of_nonneg h] at he'
  linarith only [he']

end
end Theory.KitaevCut.Odds
