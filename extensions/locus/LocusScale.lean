import LocusBinomial

/-!
# The unit interval in the coefficient and coupling variables
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Locus
open Return Splice _root_.Theory.KitaevCut.Localization Descent Walk Filter Matrix Join Set KitaevLimit
open scoped Topology Real Kronecker
noncomputable section

variable {m n k i j L : ℕ} {x y u v e s t r a b p : ℝ}


def parameter (t : ℝ) := t/(3+t)

def physical (x : ℝ) := (1-x)/(2+x)

def coordinate (a : ℝ) := (1-2*a)/(1+a)

def zeroSet : Set ℝ := {x | x ∈ Icc (0:ℝ) 1 ∧ densityE (physical x) = 0}

theorem parameter_mem (ht : 0 < t) : parameter t ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos ht (by positivity),(div_lt_one (by positivity : 0 < 3+t)).mpr (by linarith)⟩

theorem physical_mem (hx : x ∈ Icc (0:ℝ) 1) : physical x ∈ Icc (0:ℝ) (1/2) := by
  have h := hx.1
  exact ⟨div_nonneg (sub_nonneg.mpr hx.2) (by positivity),
    (div_le_iff₀ (by positivity : 0 < 2+x)).mpr (by linarith)⟩

theorem physical_decreasing : StrictAntiOn physical (Icc (0:ℝ) 1) := by
  intro x hx y hy h
  have h₁ := hx.1
  have h₂ := hy.1
  rw [physical,physical,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h]

theorem of_parameter (ht : 0 < t) : physical (parameter t) = 1/(2+t) := by
  unfold physical parameter
  field_simp
  ring

theorem coordinate_mem (ha : a ∈ Icc (0:ℝ) (1/2)) : coordinate a ∈ Icc (0:ℝ) 1 := by
  have h := ha.1
  refine ⟨div_nonneg (by linarith [ha.2]) (by positivity),?_⟩
  exact (div_le_one (by positivity : 0 < 1+a)).mpr (by linarith)

theorem of_coordinate (ha : a ∈ Icc (0:ℝ) (1/2)) : physical (coordinate a) = a := by
  have h := ha.1
  unfold physical coordinate
  field_simp
  ring

theorem find_parameter (hx : x ∈ Ioo (0:ℝ) 1) : ∃ t > 0, parameter t = x := by
  have h₀ := hx.1
  have h₁ := sub_pos.mpr hx.2
  refine ⟨3*x/(1-x),by positivity,?_⟩
  unfold parameter
  field_simp
  ring

theorem zero_mem : (0:ℝ) ∈ zeroSet := by
  exact ⟨by norm_num,by simp only [physical,sub_zero,add_zero,density_half]⟩

theorem density_cont :
    ContinuousOn (fun x => densityE (physical x)) (Icc (0:ℝ) 1) := by
  have hp : ContinuousOn physical (Icc (0:ℝ) 1) := by
    intro x hx
    have h := hx.1
    unfold physical
    fun_prop (disch := positivity)
  exact density_continuous.comp hp (fun _ hx => physical_mem hx)

theorem closed : IsClosed zeroSet :=
  density_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0:ℝ)))

end
end Theory.KitaevCut.Locus
