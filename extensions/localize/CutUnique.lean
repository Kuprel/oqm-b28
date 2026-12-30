import CutAngle

/-!
# A sufficient test for a unique positive determinant root

The first part applies at any size. The last part instantiates the error
budget used by the integer implementation for up to 30 bits.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Localization
open Matrix Join Filter Set KitaevLimit
open scoped Topology
noncomputable section

variable {n : ℕ} {t c d : ℝ}

variable {u v w a : Cube n → ℝ} {b e s : ℝ} {H : Mat n}

theorem Angle.cross (h : Angle n c d b w) (ht : 0 < t) (hr : (D t n).det = 0)
    (hu : Good (D t n) u 0) (hv : v ⬝ᵥ v = 1) :
    w ⬝ᵥ (direction n *ᵥ v) - b ≤ u ⬝ᵥ (direction n *ᵥ v) :=
  compare_direction hv h.nonneg (h.bound t ht hr u hu)

theorem Angle.direction_lower (h : Angle n c d b w)
    (ht : 0 < t) (hr : (D t n).det = 0) (hu : Good (D t n) u 0)
    (hs : 0 < s) (hsr : (D s n).det = 0) (hv : Good (D s n) v 0) :
    w ⬝ᵥ (direction n *ᵥ w) - 2*b ≤ u ⬝ᵥ (direction n *ᵥ v) := by
  have a := h.cross hs hsr hv h.unit
  rw [symm_dot (direction_symm n) v,dotProduct_comm _ w] at a
  linarith [h.cross ht hr hu hv.unit]

theorem Angle.unique (h : Angle n c d b w) (hg : 2*b < w ⬝ᵥ (direction n *ᵥ w)) :
    ∃! t : ℝ, 0 < t ∧ (D t n).det = 0 := by
  obtain ⟨hs,hsr⟩ := (firstRoot_least n).1
  obtain ⟨v,hv⟩ := root_witness hs hsr
  refine ⟨firstRoot n,⟨hs,hsr⟩,?_⟩
  rintro t ⟨ht,hr⟩
  obtain ⟨u,hu⟩ := root_witness ht hr
  exact same_root ht hu hv (lt_of_lt_of_le (sub_pos.mpr hg)
    (h.direction_lower ht hr hu hs hsr hv))

theorem Angle.refine_radius (h : Angle n c d b w) (hg : 1/2+b ≤ w ⬝ᵥ (direction n *ᵥ w))
    (he : 0 ≤ e) (herr : q (D c n) w ≤ e^2)
    (ht : 0 < t) (hr : (D t n).det = 0) : |t-c| ≤ min d (2*e) := by
  obtain ⟨u,hu⟩ := root_witness ht hr
  have h₁ : 1/2 ≤ u ⬝ᵥ (direction n *ᵥ w) := by linarith [h.cross ht hr hu h.unit]
  have h₂ : 0 ≤ u ⬝ᵥ (direction n *ᵥ w) := by linarith
  have a := dot_cauchy u (D c n *ᵥ w)
  rw [hu.unit,one_mul] at a
  have bound := (sq_le_sq.mp (a.trans herr)).trans_eq (abs_of_nonneg he)
  have eq : u ⬝ᵥ (D c n *ᵥ w) = -((t-c)*(u ⬝ᵥ (direction n *ᵥ w))) := by
    linarith [pairing ht hu c w]
  rw [eq,abs_neg,abs_mul,abs_of_nonneg h₂] at bound
  refine le_min (h.width t ht hr) ?_
  linarith [mul_le_mul_of_nonneg_left h₁ (abs_nonneg (t-c))]

theorem certificate30 (hn : n ≤ 30) (hc : 0 < c)
    (hd : 0 ≤ d) (hd' : d ≤ 1/100000)
    (hw : ∀ i, 0 < w i) (hu : w ⬝ᵥ w = 1)
    (hg : 1 ≤ w ⬝ᵥ (direction n *ᵥ w))
    (enc : Enclosure c d H w a)
    (v : Flow (D c n * D c n) w 30 320 (vac n))
    (hrow : ∀ i, -(1/10000000 : ℝ) * w i ≤ ((D c n * D c n) *ᵥ w) i)
    (he : 0 ≤ e) (herr : q (D c n) w ≤ e^2) :
    (∃! t : ℝ, 0 < t ∧ (D t n).det = 0) ∧
    (∀ t, 0 < t → (D t n).det = 0 → |t-c| ≤ min d (2*e)) ∧
    (∀ t, 0 < t → (D t n).det = 0 → ∀ u, Good (D t n) u 0 →
       1/5 ≤ u ⬝ᵥ (direction n *ᵥ u)) := by
  have hθ : Angle n c d (2/5) w := by
    refine angle_of_flow enc hc hw hu (by norm_num) (by norm_num) v hrow ?_
    have hn₁ : (n:ℝ)+1 ≤ 31 := by exact_mod_cast (show n+1 ≤ 31 by omega)
    have ha := mul_le_mul hn₁ (pow_le_pow_left₀ hd hd' 2) (sq_nonneg d) (by norm_num)
    have hb := mul_le_mul (add_le_add_left ha (1/10000000 : ℝ)) hn₁
      (by positivity) (by norm_num)
    linarith
  refine ⟨hθ.unique (by linarith),fun _ => hθ.refine_radius (by linarith) he herr,?_⟩
  intro t ht hr u hw'
  linarith [hθ.direction_lower ht hr hw' ht hr hw']

end
end Theory.KitaevCut.Localization
