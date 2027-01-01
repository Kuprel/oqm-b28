import SiteBitsGap
import HalfSiteRay

/-!
# A certificate positive at one site for all roots and all positive field changes
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Theory.KitaevCut.SiteBits
open Matrix Filter Set Join KitaevLimit Split TiltField Theory.KitaevCut.Localization
open SiteProof CutBits PackedCut Barrier
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}
set_option exponentiation.threshold 512
variable {X Y Z J F : ℕ} {P H M e : ℤ} {w z f : Cube n → ℤ}

def check (n i : ℕ) (P H : ℤ) (X Z F : ℕ) : Bool :=
  small width 127 (2^n) F && firstCheck n i F &&
    baseCheck n i (P-H) X Z F && baseCheck n i (P+H) X Z F

theorem checked (hi : i < n) (hc : passes n P H M X Y Z J = true)
    (hv : check n i P H X Z F = true) :
    Rows i P H (raw width n X) (raw width n Z) (bias 127 n F) := by
  simp only [check,Bool.and_eq_true] at hv
  simp only [passes,Bool.and_eq_true] at hc
  have g := input_true hc.1.1.1.1.1.1
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hv
  have a := g.numerator
  have b := g.low
  have c := g.high
  exact ⟨sign_ok hi h1 h2,
    base_ok hi g.count (by rw [abs_le];omega) g.fst g.trd h1 h3,
    base_ok hi g.count (by rw [abs_le];omega) g.fst g.trd h1 h4⟩

def Local (n i : ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → (D t n).det = 0 → ∀ u, Good (D t n) u 0 →
    0 < u ⬝ᵥ (OneField.spin n i *ᵥ u) ∧
      ∀ r : ℝ, 0 < r → (chargeAt t r n i).det ≠ 0

theorem local_of_check (hi : i < n) (hc : passes n P H M X Y Z J = true)
    (hv : check n i P H X Z F = true) : Local n i := by
  have h := checked hi hc hv
  have g := cert_of_passes hc
  intro t ht hr u hu
  refine ⟨h.local_pos g ht hr hu hi,?_⟩
  intro r hr' hz
  obtain ⟨_,_,hp,_⟩ := HalfSite.perron_zero (ready ht hi hr'.le) hz
  exact h.no_zero g ht hr hu hr' hp

def AllSites (n : ℕ) : Prop := ∀ i : ℕ, 0 < i → i < n → Local n i

theorem full (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ∃ᶠ n in atTop, AllSites n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra hf
  obtain ⟨n,good,t,ht,i,hp',hi,_,_,u,_,hu,_,hl,_⟩ :=
    (h.and_eventually (OneField.necessary hp hf)).exists
  have hz : (D t n).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨u,hu.ne,by rw [hu.eig,zero_smul]⟩
  exact hl.not_ge (good i hp' hi t ((firstRoot_least n).1.1.trans ht.1) hz u hu).1.le

end
end Theory.KitaevCut.SiteBits
