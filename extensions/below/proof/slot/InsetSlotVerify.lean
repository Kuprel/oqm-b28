import InsetSlotEquation

/-!
# Extracting the exact identities and their fixed point images
-/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Slot.Plan
open Shell Ends.Line Matrix Finset
noncomputable section
variable {a b : Side} {p : Plan} {r : ℕ}

theorem Checked.ident (h : p.Checked a b) (hr : r < 2964) :
    (0 < p.times r ∧ (p.propose a b r).cap + (p.explain a b r).cap < radix) ∧
      (p.propose a b r).code = (p.explain a b r).code := by
  simpa only [Plan.same,Bool.and_eq_true,decide_eq_true_eq] using h.same r hr

theorem Checked.digit (h : p.Checked a b) (hr : r < 2964) :
    (((((0 < p.radius r ∧ p.radius r ≤ 2 * p.den r) ∧ 4 * p.radius r ≤ radix) ∧
      4 * (p.diff r).cap ≤ radix) ∧ Board.checkRaw 525 Iron.radius p.image r = true) ∧
      (slab 525 p.image).check 525 (2^240) r = true) ∧
      tight 525 (p.radius r) (p.diff r).code = true := by
  simpa only [Plan.round,Bool.and_eq_true,decide_eq_true_eq] using h.round r hr

theorem Checked.positive (h : p.Checked a b) (hr : r < 2964) : 0 < p.den r := by
  have hh := (h.digit hr).1.1.1.1.1
  omega

theorem Checked.image (h : p.Checked a b) : Board.Fits 2964 525 (slab 525 p.image) :=
  fit_slab (fun _ hi => (h.digit hi).1.1.2)

theorem Checked.short_ok (h : p.Checked a b) (hr : r < 2964) :
    (p.short r).valid 525 := by
  have ht := h.image.checked (r := 2^240) (by decide) (by decide)
    (by change 4*Iron.radius ≤ radix; decide) (fun _ hi => (h.digit hi).1.2)
  exact ⟨h.image.packed _ hr,ht _ hr⟩

theorem exact_ok (p : Plan) (r : ℕ) : (p.exact r).valid 525 :=
  combine_ok _ (fun _ => Form.pos_ok (by omega))

def coeff (p : Plan) (r j : ℕ) := ((p.exact r).entry j:ℝ) / p.den r

theorem Checked.close (h : p.Checked a b) (hr : r < 2964) (j : ℕ) (hj : j < 525) :
    |p.coeff r j - (((slab 525 p.image).cell r j):ℝ)/scale| ≤ 1/2^223 := by
  have hv : (p.diff r).valid 525 :=
    ((p.exact_ok _).by_int _).minus ((h.short_ok hr).by_int _)
  have hh := h.digit hr
  obtain ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,_⟩,_⟩,h4⟩ := hh
  have ht := (hv.tight_bound h0 h2 h3 h4 j hj).trans (Int.ofNat_le.mpr h1)
  have he : |(scale:ℝ) * (p.exact r).entry j -
      (p.den r:ℝ) * (slab 525 p.image).cell r j| ≤ 2 * (p.den r:ℝ) := by
    simp only [diff,Form.sub,Form.mul,short] at ht
    exact_mod_cast ht
  have hd : 0 < (p.den r:ℝ) := by exact_mod_cast h.positive hr
  have hs : 0 < (scale:ℝ) := by exact_mod_cast scale_pos
  rw [coeff,div_sub_div _ _ hd.ne' hs.ne',abs_div,abs_of_pos (mul_pos hd hs),
    div_le_iff₀ (mul_pos hd hs)]
  rw [_root_.mul_comm _ (scale:ℝ)]
  exact he.trans (by norm_num [scale]; linarith)

theorem Checked.raw (h : p.Checked a b) (hr : r < 2964) (x : ℕ → ℝ) :
    (p.propose a b r).run 2964 x = (p.explain a b r).run 2964 x := by
  have he := h.ident hr
  have ha : (p.propose a b r).valid 2964 := (coord_ok _ _ _).by_int _
  have hb : (p.explain a b r).valid 2964 :=
    ((combine_ok _ (fun _ => coord_ok _ _ _)).by_int _).plus
      (combine_ok _ (equation_ok h.left h.right))
  exact ha.identity x hb he.1.2 he.2

end
end Theory.KitaevCut.Inset.Machine.Iron.Slot.Plan
