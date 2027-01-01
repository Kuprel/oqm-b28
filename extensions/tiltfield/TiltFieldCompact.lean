import TiltFieldPositive

/-!
# Closed sets of parameter values reached by positive eigendirections
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.TiltField
open Matrix Filter Set Join KitaevLimit OneField Split Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι ℝ} {F : ℝ → Matrix ι ι ℝ} {b : ℝ} {u v : ι → ℝ}
  {f : (ι → ℝ) → ℝ}

def region (F : ℝ → Matrix ι ι ℝ) (b : ℝ) : Set (ℝ × (ι → ℝ)) :=
  {p | p.1 ∈ Icc (0:ℝ) b ∧ p.2 ⬝ᵥ p.2 = 1 ∧ (∀ i, 0 ≤ p.2 i) ∧
    F p.1 *ᵥ p.2 = (p.2 ⬝ᵥ (F p.1 *ᵥ p.2)) • p.2}

theorem compact_region (hF : Continuous F) (b : ℝ) : IsCompact (region F b) := by
  have c1 : Continuous fun p : ℝ × (ι → ℝ) => F p.1 *ᵥ p.2 :=
    (hF.comp continuous_fst).matrix_mulVec continuous_snd
  have c2 : Continuous fun p : ℝ × (ι → ℝ) => p.2 ⬝ᵥ (F p.1 *ᵥ p.2) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd).mul ((continuous_apply i).comp c1)
  have e : region F b = (Icc (0:ℝ) b ×ˢ {v : ι → ℝ | v ⬝ᵥ v = 1}) ∩
      ((⋂ i, {p | 0 ≤ p.2 i}) ∩ {p | F p.1 *ᵥ p.2 = (p.2 ⬝ᵥ (F p.1 *ᵥ p.2)) • p.2}) := by
    ext p
    simp only [region,mem_ofPred_eq,mem_inter_iff,mem_prod,mem_iInter,and_assoc]
  rw [e]
  refine (isCompact_Icc.prod sphere_compact).inter_right ((?_ : IsClosed _).inter ?_)
  · exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)
  · exact isClosed_eq c1 (c2.smul continuous_snd)

theorem of_region (h : Ready (F r)) (hv : (r,v) ∈ region F b) :
    Positive (F r) v (v ⬝ᵥ (F r *ᵥ v)) := by
  obtain ⟨-,hv1,hv2,hv3⟩ := hv
  have hn : v ≠ 0 := by
    intro he
    change v ⬝ᵥ v = 1 at hv1
    simp [he] at hv1
  refine ⟨pos_of_nonneg h.neg h.conn hv2 hn (E := (v ⬝ᵥ (F r *ᵥ v))^2) ?_,hv3⟩
  change F r *ᵥ v = (v ⬝ᵥ (F r *ᵥ v)) • v at hv3
  generalize v ⬝ᵥ (F r *ᵥ v) = a at hv3 ⊢
  rw [← mulVec_mulVec,hv3,mulVec_smul,hv3,smul_smul,pow_two]

def parts (F : ℝ → Matrix ι ι ℝ) (b : ℝ) (f : (ι → ℝ) → ℝ) (c : ℝ) :=
  Prod.fst '' (region F b ∩ {p | 0 ≤ c * f p.2})

theorem parts_closed (hF : Continuous F) (hf : Continuous f) (b c : ℝ) :
    IsClosed (parts F b f c) := by
  have z := (compact_region hF b).inter_right
    (isClosed_le (continuous_const (y := (0 : ℝ))) ((continuous_const (y := c)).mul (hf.comp continuous_snd)))
  exact (z.image continuous_fst).isClosed

omit [DecidableEq ι] in
theorem parts_mem (F : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ)
    {c : ℝ} (ht : t ∈ Icc (0:ℝ) b) (hu : Positive (F t) u s)
    (h1 : u ⬝ᵥ u = 1) (h : 0 ≤ c * f u) : t ∈ parts F b f c := by
  refine ⟨(t,u),⟨⟨ht,h1,fun i => (hu.pos i).le,?_⟩,h⟩,rfl⟩
  change F t *ᵥ u = (u ⬝ᵥ (F t *ᵥ u)) • u
  rw [hu.eig,dotProduct_smul,h1,smul_eq_mul,mul_one]
end

end
end Theory.KitaevCut.TiltField
