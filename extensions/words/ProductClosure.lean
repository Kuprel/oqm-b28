import ProductWords

/-!
# An invariant family can certify every word length at once

Each generator and its two images can be checked over the integers.
The positive denominator may depend on the image.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products
open _root_.Theory.KitaevCut.Localization Filter Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

variable {ι : Type} [Fintype ι]

def represents (r : ι → Vec n) (x : Vec n) : Prop :=
  ∃ d : ℤ, 0 < d ∧ ∃ z : ι → ℤ, (∀ i, 0 ≤ z i) ∧ d • x = ∑ i, z i • r i

structure Certificate (r : ι → Vec n) : Prop where
  start : represents r (Pi.single (vac n) 1)
  closed : ∀ b i, represents r (move n b *ᵥ r i)
  pair : ∀ i j, 0 ≤ r i ⬝ᵥ (gap n *ᵥ r j)

variable {rays : ι → Vec n}

theorem nonneg_on (v : Vec n) {x : Vec n} (hx : represents rays x)
    (h : ∀ i, 0 ≤ rays i ⬝ᵥ v) : 0 ≤ x ⬝ᵥ v := by
  obtain ⟨d,hd,z,hz,e⟩ := hx
  apply nonneg_of_mul_nonneg_right _ hd
  rw [← smul_eq_mul,← smul_dotProduct,e,sum_dotProduct]
  exact Finset.sum_nonneg fun i _ => by
    rw [smul_dotProduct,smul_eq_mul]
    exact mul_nonneg (hz i) (h i)

theorem on_word (hc : Certificate rays) (x : List Bool) (v : Vec n)
    (h : ∀ i, 0 ≤ rays i ⬝ᵥ v) : 0 ≤ word n x ⬝ᵥ v := by
  induction x generalizing v with
  | nil => exact nonneg_on v hc.start h
  | cons b x ih =>
    change 0 ≤ (move n b *ᵥ word n x) ⬝ᵥ v
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
    apply ih
    intro i
    rw [dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
    exact nonneg_on v (hc.closed b i) h

theorem words_of_certificate (hc : Certificate rays) : Words n := by
  intro x y
  apply on_word hc
  intro i
  rw [dotProduct_mulVec,dotProduct_comm]
  apply on_word hc
  intro j
  rw [dotProduct_comm, ← dotProduct_mulVec]
  exact hc.pair i j

theorem single_of_certificates
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (ok : ∀ N : ℕ, ∃ n ≥ N, ∃ d : ℕ, ∃ r : Fin d → Vec n, Certificate r) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_words hp
  intro N
  obtain ⟨n,hn,_,_,hc⟩ := ok N
  exact ⟨n,hn,words_of_certificate hc⟩

end
end Theory.KitaevCut.Products
