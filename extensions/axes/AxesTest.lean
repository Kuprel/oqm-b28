import AxesPath

/-!
# The coefficient certificate and the thermodynamic conclusion
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.Axes
open Finset Matrix KitaevLimit Set
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

/-- A certificate uses finitely many variables. One can use one per
field, or collect equal variables before forming the coefficient arrays. -/
def Certificate (n : ℕ) : Prop :=
  ∃ (k : ℕ) (E : Fin k → Bool) (S : Finset (Fin k → ℕ))
      (A B : (Fin k → ℕ) → ℝ) (i j : ℕ),
    Ranked S (fun _ => 1) A B i ∧ Ranked S (speed E) A B j ∧
    ∀ t : ℝ, 0 < t → (D t n).det =
      value S A (fields E (fun _ => 1) t) - value S B (fields E (fun _ => 1) t)

theorem Certificate.after_root (h : Certificate n) (ha : 0 < a)
    (hab : a < b) (hz : (D a n).det = 0) : 0 < (D b n).det := by
  obtain ⟨k,E,S,A,B,i,j,g,w,e⟩ := h
  rw [e _ ha] at hz
  rw [e _ (ha.trans hab)]
  exact one_crossing g w (fun _ => zero_lt_one) ha hab hz

theorem Certificate.unique (h : Certificate n) : ∃! t : ℝ, 0 < t ∧ (D t n).det = 0 := by
  refine ⟨firstRoot n,(firstRoot_least n).1,?_⟩
  rintro y ⟨hy,hz⟩
  have low := (firstRoot_least n).2 ⟨hy,hz⟩
  rcases low.eq_or_lt with e | lt
  · exact e.symm
  have high := h.after_root (firstRoot_least n).1.1 lt (firstRoot_least n).1.2
  exact False.elim (high.ne' hz)

/-- Certificates at an unbounded sequence of sizes suffice. -/
theorem single_of_certificates
    (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (h : ∀ N : ℕ, ∃ n ≥ N, Certificate n) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_at_most_two hp
  intro N
  obtain ⟨n,hn,c⟩ := h N
  exact ⟨n,hn,fun _ _ _ ha hab hbc hz _ => (c.after_root ha (hab.trans hbc) hz).ne'⟩

end
end Theory.KitaevCut.Axes
