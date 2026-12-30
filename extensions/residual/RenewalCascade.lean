import RenewalLyapunov

/-!
# Stability of three groups of coordinates

The first group evolves on its own, the second is a one-step delay
of the first, and the last is driven by both. Adjust the three weights
to absorb the two couplings while preserving strict contraction.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Machine
noncomputable section

variable {E : Type} {T : Bool → E → E} {r θ η : ℝ}
  {b X A B C : E → ℝ}

def Majorized (f g : E → ℝ) : Prop :=
  ∃ d : ℝ, 0 ≤ d ∧ ∀ z, f z ≤ d*g z

theorem cascade_step {l m x y z a c h : ℝ} (hθ : θ < η)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 0 ≤ x) (hs : 0 ≤ y) (ht : 0 ≤ z)
    {D K : ℝ} (hu : m*D+K ≤ (η-θ)*l) (hv : K ≤ η*m)
    (ha : a ≤ θ*x) (hc : c ≤ D*x) (hh : h ≤ θ*z+K*(x+y)) :
    l*a + m*c + h ≤ η*(l*x+m*y+z) := by
  linarith [mul_le_mul_of_nonneg_right hu hn, mul_le_mul_of_nonneg_right hv hs,
    mul_le_mul_of_nonneg_right hθ.le ht, mul_le_mul_of_nonneg_left ha
      (by linarith : 0 ≤ l), mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ m)]

theorem cascade (h0 : 0 ≤ θ) (h1 : θ < 1)
    (ha : ∀ z, 0 ≤ A z) (hb : ∀ z, 0 ≤ B z) (hc : ∀ z, 0 ≤ C z)
    (hs : ∀ z, b z^2 + push T r X z ≤ X z)
    (hX : Majorized (fun z => -X z) (fun z => A z+B z+C z))
    (hA : ∀ z, push T r A z ≤ θ*A z)
    (hB : Majorized (push T r B) A)
    (hC : Majorized (fun z => push T r C z-θ*C z) (fun z => A z+B z)) :
    Storage T r b X := by
  obtain ⟨D,hD,hb'⟩ := hB
  obtain ⟨K,hK,hc'⟩ := hC
  obtain ⟨S,hS,hx'⟩ := hX
  let η := (θ+1)/2
  have hη : 0 < η := by unfold η; linarith
  have ht : θ < η := by unfold η; linarith
  let m := 1 + K/η
  let l := 1 + (m*D+K)/(η-θ)
  have hm : 1 ≤ m := le_add_of_nonneg_right (div_nonneg hK hη.le)
  have hp : 0 ≤ m := by linarith
  have hq := sub_pos.mpr ht
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have hu : m*D+K ≤ (η-θ)*l := by
    unfold l
    rw [_root_.mul_add, mul_div_cancel₀ _ hq.ne']
    linarith
  have hv : K ≤ η*m := by
    unfold m
    rw [_root_.mul_add, mul_div_cancel₀ _ hη.ne']
    linarith
  apply storage_of_envelope (Y := fun z => S*(l*A z+m*B z+C z)) hη.le
    (by unfold η; linarith) hs
  · intro z
    have hh := cascade_step ht hl hm (ha z) (hb z) (hc z) hu hv (hA z) (hb' z)
      (sub_le_iff_le_add'.mp (hc' z))
    unfold push at hh ⊢
    linarith [mul_le_mul_of_nonneg_left hh hS]
  · intro z
    apply le_trans (hx' z)
    apply mul_le_mul_of_nonneg_left _ hS
    linarith [le_mul_of_one_le_left (ha z) hl,le_mul_of_one_le_left (hb z) hm]

theorem Majorized.weaken {f g : E → ℝ} (h : Majorized f A)
    (hf : ∀ z, g z ≤ f z) : Majorized g A := by
  obtain ⟨d,hd,hb⟩ := h
  exact ⟨d,hd,fun z => (hf z).trans (hb z)⟩

theorem Majorized.add {f g : E → ℝ} (hf : Majorized f A) (hg : Majorized g A) :
    Majorized (fun z => f z+g z) A := by
  obtain ⟨d,hd,h1⟩ := hf
  obtain ⟨k,hk,h2⟩ := hg
  exact ⟨d+k,add_nonneg hd hk,fun z => by rw [_root_.add_mul]; exact add_le_add (h1 z) (h2 z)⟩

theorem Majorized.scale {f : E → ℝ} (hf : Majorized f A) {k : ℝ} (hk : 0 ≤ k) :
    Majorized (fun z => k*f z) A := by
  obtain ⟨d,hd,h1⟩ := hf
  exact ⟨k*d,mul_nonneg hk hd,fun z => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h1 z) hk⟩

end
end Theory.KitaevCut.Renewal.Machine
