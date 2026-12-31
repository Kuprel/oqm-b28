import ResetLazy

/-!
# A closed homogeneous inequality for unnormalized vectors
-/

set_option autoImplicit false
set_option maxHeartbeats 340000
namespace Theory.KitaevPauli.Ring.Reset
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β : ℝ}

variable {u v : Vec n}

def Compare (u v : Vec n) : Prop :=
  size n * (flat n ⬝ᵥ u) * (flat n ⬝ᵥ v) * (u ⬝ᵥ (extra n *ᵥ v)) ≤
    (flat n ⬝ᵥ (extra n *ᵥ u)) * (flat n ⬝ᵥ (extra n *ᵥ v)) * (u ⬝ᵥ v)

theorem pair_le_iff (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    pair u v ≤ mean u * mean v ↔ Compare u v := by
  have hf : ∀ i, 0 < flat n i := fun _ => zero_lt_one
  have hn := size_pos n
  have hx := dot_pos hf hu
  have hy := dot_pos hf hv
  have hz := dot_pos hu hv
  unfold mean pair Compare
  field_simp

theorem compare_smul (h : Compare u v) (s t : ℝ) : Compare (s • u) (t • v) := by
  unfold Compare at *
  simp only [mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (s*t))]

theorem closed_compare (n : ℕ) : IsClosed {z : Vec n × Vec n | Compare z.1 z.2} := by
  have hu : Continuous (fun z : Vec n × Vec n => extra n *ᵥ z.1) :=
    continuous_const.matrix_mulVec continuous_fst
  have hv : Continuous (fun z : Vec n × Vec n => extra n *ᵥ z.2) :=
    continuous_const.matrix_mulVec continuous_snd
  have hf : Continuous (fun _ : Vec n × Vec n => flat n) := continuous_const
  exact isClosed_le
    (((continuous_const.mul (hf.dotProduct continuous_fst)).mul
      (hf.dotProduct continuous_snd)).mul (continuous_fst.dotProduct hv))
    (((hf.dotProduct hu).mul (hf.dotProduct hv)).mul (continuous_fst.dotProduct continuous_snd))

theorem compare_limit {f g : ℕ → Vec n} (hf : Tendsto f atTop (𝓝 u))
    (hg : Tendsto g atTop (𝓝 v)) (h : ∃ᶠ k in atTop, Compare (f k) (g k)) :
    Compare u v := by
  have ht : Tendsto (fun k => (f k,g k)) atTop (𝓝 (u,v)) := hf.prodMk_nhds hg
  have h' : ∃ᶠ k in atTop, (f k,g k) ∈ {z : Vec n × Vec n | Compare z.1 z.2} := h
  change (u,v) ∈ {z : Vec n × Vec n | Compare z.1 z.2}
  apply (closed_compare n).mem_of_frequently_of_tendsto (f := fun k => (f k,g k)) h' ht

end
end Theory.KitaevPauli.Ring.Reset
