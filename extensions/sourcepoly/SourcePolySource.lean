import CutDirection

/-!
# Testing a positive root with just one source
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.SourcePoly
open Finset Matrix KitaevLimit Set
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

open Theory.KitaevCut.Localization
abbrev Column (n : ℕ) := Cube n → ℝ

variable {f u v : Column n}

def Admissible (f : Column n) : Prop :=
  (∀ i, 0 ≤ f i) ∧ ∃ i, 0 < f i

def delta (n : ℕ) : Column n :=
  fun x => if x = vac n then 1 else 0

theorem admissible_delta (n : ℕ) : Admissible (delta n) := by
  refine ⟨fun i => ?_,vac n,by simp [delta]⟩
  unfold delta
  split <;> simp

theorem admissible_ones (n : ℕ) : Admissible (fun _ : Cube n => (1:ℝ)) :=
  ⟨fun _ => zero_le_one, vac n, one_pos⟩

theorem Admissible.detect (h : Admissible f) (ht : 0 < t)
    (he : D t n *ᵥ v = a • f) (hz : (D t n).det = 0) : a = 0 := by
  obtain ⟨u,hu⟩ := root_witness ht hz
  obtain ⟨i,hi⟩ := h.2
  have k := site ht n
  have hp : 0 < u ⬝ᵥ f := sum_pos'
    (fun j _ => mul_nonneg (hu.nonneg j) (h.1 j))
    ⟨i,mem_univ _,mul_pos (hu.pos k.neg k.conn i) hi⟩
  have e := symm_dot k.dsym u v
  rw [he,kernel hu,zero_dotProduct,dotProduct_smul,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_right hp.ne'

theorem Admissible.detect_iff (h : Admissible f) (ht : 0 < t)
    (he : D t n *ᵥ v = a • f) (hv : v ≠ 0) :
    (D t n).det = 0 ↔ a = 0 := by
  refine ⟨h.detect ht he,fun ha => Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv,?_⟩⟩
  rw [he,ha,zero_smul]

theorem Admissible.one_sign (h : Admissible f) (ht : 0 < t)
    (he : D t n *ᵥ v = a • f) (hz : (D t n).det = 0) :
    D t n *ᵥ v = 0 := by
  rw [he,h.detect ht he hz,zero_smul]

/-- With different sources and two kernels, the matrix of the linear
part of the pencil gives a bilinear test for the equality of the roots. -/
theorem cross_root {g : Column n} (hf : Admissible f) (hg : Admissible g)
    (ha : 0 < a) (hb : 0 < b) (he : D a n *ᵥ u = x • f) (hk : D b n *ᵥ v = y • g)
    (hz : (D a n).det = 0) (hw : (D b n).det = 0)
    (h : u ⬝ᵥ (direction n *ᵥ v) ≠ 0) : a = b := by
  have e := symm_dot (site ha n).dsym u v
  rw [hf.one_sign ha he hz,zero_dotProduct,affine a b,add_mulVec,hg.one_sign hb hk hw,
    zero_add,smul_mulVec,dotProduct_smul,smul_eq_mul] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right h)

end
end Theory.KitaevCut.SourcePoly
