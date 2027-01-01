import SiteProofEndpoint

/-!
# Convert integer checks into a strict local slope at the unique cut root
-/

set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Theory.KitaevCut.SiteProof
open Matrix Filter Set Join KitaevLimit OneField Split TiltField Theory.KitaevCut.Localization
open scoped Topology
noncomputable section

variable {n i m : ℕ} {t a r s p : ℝ}

open PackedCut CutBits Barrier
variable {P H M : ℤ} {w y z f : Cube n → ℤ} {u : Cube n → ℝ}

theorem Rows.witness (h : Rows i P H w z f) (hc : Cert P H M w y z)
    (ht : 0 < t) (hr : (D t n).det = 0) (hu : Good (D t n) u 0) :
    ∃ v, Witness t i u v := by
  have e := abs_lt.mp (hc.check.result.2.1 t ht hr)
  have b : t ∈ Icc (((P-H : ℤ) : ℝ)/den) (((P+H : ℤ) : ℝ)/den) := by
    rw [Int.cast_sub,Int.cast_add,sub_div,add_div]
    constructor <;> linarith only [e.1,e.2]
  obtain ⟨c,hp,he⟩ := hc.check.uniform.test.band ht hr hu
  refine ⟨_,Witness.rescale hp (a₀ := vec f) ⟨?_,?_⟩⟩
  · intro x
    rw [← diagonal]
    exact_mod_cast h.sign x
  · intro x
    exact between b _ _ (at_end he (h.low x)) (at_end he (h.high x))

theorem Rows.local_pos (h : Rows i P H w z f) (hc : Cert P H M w y z)
    (ht : 0 < t) (hr : (D t n).det = 0) (hu : Good (D t n) u 0) (hi : i < n) :
    0 < u ⬝ᵥ (spin n i *ᵥ u) := by
  obtain ⟨_,hv⟩ := h.witness hc ht hr hu
  exact hv.strict ht hi hu

theorem Rows.no_zero (h : Rows i P H w z f) (hc : Cert P H M w y z)
    (ht : 0 < t) (hr : (D t n).det = 0) (hu : Good (D t n) u 0) (hr' : 0 < r)
    {v : Cube n → ℝ} (hv : Positive (chargeAt t r n i) v 0) : False := by
  obtain ⟨_,hw⟩ := h.witness hc ht hr hu
  exact hw.excludes ht hu hr' hv

def passesAt (n : ℕ) : Prop :=
  ∀ t ∈ Ioo (firstRoot n) (lastRoot n), ∀ u, Good (D t n) u 0 →
    ∀ i : ℕ, 0 < i → i < n → ∃ v, Witness t i u v

theorem single (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ∃ᶠ n in atTop, passesAt n) :
    ∀ a ∈ Icc p (1/2 : ℝ), densityE a = 0 := by
  by_contra hf
  obtain ⟨n,ok,t,ht,i,hp',hi,_,_,u,_,hu,_,hl,_⟩ :=
    (h.and_eventually (OneField.necessary hp hf)).exists
  obtain ⟨v,hv⟩ := ok t ht u hu i hp' hi
  exact hl.not_ge (hv.strict ((firstRoot_least n).1.1.trans ht.1) hi hu).le

end
end Theory.KitaevCut.SiteProof
