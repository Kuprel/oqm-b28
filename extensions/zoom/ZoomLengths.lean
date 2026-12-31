import ZoomScale

/-!
# Both signs on the next cut have uniformly bounded magnitude
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Zoom
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x : Vec n} {y : Vec (n+1)}

theorem trial (ht : 0 < t) (hx : Good (D t n) x 0)
    (hy : Good (D t (n+1)) y s) : s^2 ≤ t^2 := by
  let v : Cube n ⊕ Cube n → ℝ := Sum.elim x 0
  have he : s^2 * (v ⬝ᵥ v) ≤ Theory.KitaevCut.q (P t 1 (D t n) (T n)) v := hy.least v
  rw [q_P (site ht n),dot_sum v v] at he
  have h₁ : v ∘ Sum.inl = x := rfl
  have h₂ : v ∘ Sum.inr = (0 : Vec n) := rfl
  simp only [h₁,h₂,Theory.KitaevCut.q,hx.eig,hx.unit,zero_smul,mulVec_zero,dotProduct_zero] at he
  simpa using he

theorem bounded_step (ht : 0 < t) (hd : (D t n).det = 0)
    (hy : Good (D t (n+1)) y s) : 0 < s ∧ s^2 ≤ 1 := by
  obtain ⟨w,hw⟩ := root_witness ht hd
  have hl := (root_bounds ht hd).2
  refine ⟨signed_step (site ht n) ht hw hy,(trial ht hw hy).trans ?_⟩
  nlinarith

theorem bounded_negative (ht : 0 < t) (hx : Good (D t n) x s) (hs : s < 0) :
    s^2 ≤ 1 := by
  have h := ground_ge ht hx
  nlinarith

end
end Theory.KitaevCut.Zoom
