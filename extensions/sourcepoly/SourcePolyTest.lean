import SourcePolyCross

/-!
# Certifying all positive roots without an expansion of a determinant
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.SourcePoly
open Finset Matrix KitaevLimit Set
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

open Theory.KitaevCut.Localization
variable {f g : Column n} {V W : ℕ → Column n} {A B : ℕ → ℝ}

def OneColumn (n : ℕ) : Prop :=
  ∃ (m : ℕ) (f : Column n) (V : ℕ → Column n) (A B : ℕ → ℝ),
    Witness m f V A ∧ Ordered m A B

def TwoColumns (n : ℕ) : Prop :=
  ∃ (l m : ℕ) (f g : Column n) (V W : ℕ → Column n) (A B : ℕ → ℝ),
    Witness l f V A ∧ Witness m g W B ∧ PositivePairs l m V W

theorem Witness.equal (h : Witness m f V A) (ho : Ordered m A B)
    (ha : 0 < a) (hb : 0 < b) (hx : (D a n).det = 0) (hy : (D b n).det = 0) : a = b := by
  apply ho.strict.injOn (show a ∈ Ioi (0:ℝ) from ha) (show b ∈ Ioi (0:ℝ) from hb)
  simp only [h.vanishes ha hx,h.vanishes hb hy,zero_div]

theorem Witness.mass_ratio (h : Witness m f V A) (ho : Ordered m A (total V))
    (ht : 0 < t) :
    (D t n).det = 0 ↔ poly m A t / (∑ x, curve m V t x) = 0 := by
  rw [h.mass, h.zero_iff ht (ho.positive ht).ne',div_eq_zero_iff]
  exact (or_iff_left (ho.positive ht).ne').symm

theorem unique (h : OneColumn n ∨ TwoColumns n) :
    ∃! t : ℝ, 0 < t ∧ (D t n).det = 0 := by
  obtain ⟨ha,hz⟩ := (firstRoot_least n).1
  refine ⟨firstRoot n,⟨ha,hz⟩,?_⟩
  rintro y ⟨hy,hw⟩
  rcases h with ⟨m,f,V,A,B,hV,hO⟩|⟨l,m,f,g,V,W,A,B,hV,hW,hP⟩
  · exact hV.equal hO hy ha hw hz
  exact hP.equal hV hW hy ha hw hz

/-- The choice of test, sources, degrees and auxiliary denominators
may all depend on the selected size. -/
theorem single_of_columns
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ∀ N : ℕ, ∃ n ≥ N, OneColumn n ∨ TwoColumns n) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_at_most_two hp
  intro N
  obtain ⟨n,hn,hc⟩ := h N
  refine ⟨n,hn,?_⟩
  intro a b c ha hab _ hx hy _
  exact hab.ne ((unique hc).unique ⟨ha,hx⟩ ⟨ha.trans hab,hy⟩)

end
end Theory.KitaevCut.SourcePoly
