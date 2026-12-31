import WalshTransform

/-!
# Positivity after transforming a ground vector and its first slice
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Walsh
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem flat_vac (x : Vec n) : flat x (vac (n+1)) = x (vac n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (kept x)

theorem twist_vac (x : Vec n) : twist x (vac (n+1)) = x (vac n) := by
  induction n with
  | zero => rw [twist_z];rfl
  | succ n ih =>
    change kept (twist x) (vac (n+1)) = _
    rw [keep_twist]
    exact ih (kept x)

theorem vacuum_pos {x : Vec n} (h : ∀ i, 0 < x i) : 0 < walsh x (vac n) := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [walsh_next,Pi.add_apply,flat_vac,twist_vac]
    exact add_pos (ih (fun i => h (Sum.inl i))) (ih (fun i => h (Sum.inr i)))

variable {u : Vec n}

theorem invariant (ht : 0 < t) (hu : Good (D t n) u s) :
    ∃ c : ℝ, 0 < c ∧ walsh u = c • u ∧ c*c = (2:ℝ)^n := by
  have st := site ht n
  have hp := hu.pos st.neg st.conn
  have he : D t n *ᵥ walsh u = s • walsh u := by rw [walsh_D,hu.eig,walsh_scale]
  have hsq : (D t n * D t n) *ᵥ walsh u = (s^2) • walsh u := by
    rw [← mulVec_mulVec,he,mulVec_smul,he,smul_smul,pow_two]
  obtain ⟨x,_,hx⟩ := exists_min_image univ (fun i => walsh u i / u i) univ_nonempty
  let c := walsh u x / u x
  have h : walsh u - c • u = 0 := by
    by_contra hh
    have h₁ : ∀ i, 0 ≤ (walsh u - c • u) i := by
      intro i
      exact sub_nonneg.mpr ((le_div_iff₀ (hp i)).mp (hx i (mem_univ _)))
    have h₂ : (D t n * D t n) *ᵥ (walsh u - c • u) = (s^2) • (walsh u - c • u) := by
      rw [mulVec_sub,hsq,mulVec_smul,hu.sq,smul_sub,smul_comm]
    have h₃ := pos_of_nonneg st.neg st.conn h₁ hh h₂ x
    simp [c,div_mul_cancel₀ _ (hp x).ne'] at h₃
  have hc := sub_eq_zero.mp h
  have hv := vacuum_pos hp
  rw [hc,Pi.smul_apply,smul_eq_mul] at hv
  refine ⟨c,pos_of_mul_pos_left hv (hp _).le,hc,?_⟩
  have hh := walsh_dot u u
  rwa [hc,smul_dotProduct,dotProduct_smul,hu.unit,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hh

theorem ground_pos (ht : 0 < t) (hu : Good (D t n) u s) (i : Cube n) :
    0 < walsh u i := by
  obtain ⟨c,hc,h,_⟩ := invariant ht hu
  rw [h,Pi.smul_apply,smul_eq_mul]
  exact mul_pos hc (hu.pos (site ht n).neg (site ht n).conn i)

theorem flat_pos (x : Vec n) (h : ∀ i, 0 ≤ x i) (j : Cube (n+1)) : 0 ≤ flat x j := by
  induction n with
  | zero => cases j <;> exact h _
  | succ n ih =>
    cases j with
    | inl i => exact ih (kept x) (fun a => h (Sum.inl a)) i
    | inr i => exact ih (added x) (fun a => h (Sum.inr a)) i

theorem first_pos {x y : Vec n} (h : ∀ i, 0 < (flat x + twist y) i) (j : Cube n) :
    0 < x j := by
  induction n with
  | zero =>
    have ha := h (Sum.inl j)
    have hb := h (Sum.inr j)
    rw [twist_z] at ha hb
    change 0 < x j + y j at ha
    change 0 < x j + -y j at hb
    linarith
  | succ n ih =>
    cases j with
    | inl i =>
      apply ih (x := kept x) (y := kept y) _ i
      intro j
      have hh : 0 < kept (flat x + twist y) j := h (Sum.inl j)
      rwa [keep_add,keep_twist,keep_flat] at hh
    | inr i =>
      apply ih (x := added x) (y := (-1:ℝ) • added y) _ i
      intro j
      rw [twist_scale,neg_one_smul]
      have hh : 0 < added (flat x + twist y) j := h (Sum.inr j)
      rwa [add_add,add_twist,add_flat] at hh

theorem kept_pos {v : Vec (n+1)} (hr : 0 < r) (hv : Good (D r (n+1)) v s) (j : Cube n) :
    0 < walsh (kept v) j := by
  have h := ground_pos hr hv
  rw [walsh_next] at h
  exact first_pos h j

end
end Theory.KitaevCut.Walsh
