import AxesScale

/-!
# Two independent rescalings of the chain fields
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Theory.KitaevCut.Axes
open Finset Matrix KitaevLimit Set
noncomputable section

variable {m n i j k N r s : ℕ} {a b t c p q K h z x y w d M θ : ℝ} {l : ℕ}

/-- Choose a subset of variables to scale twice as fast in the second order. -/
def speed {σ : Type} (E : σ → Bool) (i : σ) : ℕ := if E i then 2 else 1

def fields {σ : Type} (E : σ → Bool) (X : σ → ℝ) (t : ℝ) (i : σ) : ℝ :=
  X i * (if E i then t^2 else t*(t+2))

variable {σ : Type} {E : σ → Bool} {X : σ → ℝ}

theorem fields_pos (E : σ → Bool) (hX : ∀ i, 0 < X i) (ht : 0 < t) :
    ∀ i, 0 < fields E X t i := by
  intro i
  unfold fields
  apply mul_pos (hX i)
  split <;> positivity

/-- The two factors are both larger than one if the parameter increases. -/
theorem split_fields (E : σ → Bool) (X : σ → ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ u v : ℝ, 1 < u ∧ 1 < v ∧
    fields E X b = scale (speed E) v (scale (fun _ => 1) u (fields E X a)) := by
  have h : 0 < a+2 := by linarith
  have k : 0 < b+2 := by linarith
  refine ⟨((b+2)/(a+2))^2,b*(a+2)/(a*(b+2)),?_,?_,?_⟩
  · have g : 1 < (b+2)/(a+2) := (one_lt_div h).mpr (by linarith)
    nlinarith
  · rw [one_lt_div (mul_pos ha k)]
    linarith
  · funext i
    simp only [scale,fields,speed,pow_one]
    split <;> field_simp

variable [Fintype σ] [DecidableEq σ]
  {S : Finset (σ → ℕ)} {A B : (σ → ℕ) → ℝ}

theorem along_path (h : Ranked S (fun _ => 1) A B m) (g : Ranked S (speed E) A B n)
    (hX : ∀ i, 0 < X i) :
    StrictMonoOn (fun t => value S A (fields E X t) / value S B (fields E X t)) (Ioi 0) := by
  intro a ha b _ hab
  obtain ⟨u,v,hu,hv,e⟩ := split_fields E X ha hab
  have h1 := fields_pos E hX ha
  have h2 := scale_pos (fun _ => 1) h1 (lt_trans zero_lt_one hu)
  dsimp only
  rw [e]
  exact (h.grow h1 hu).trans (g.grow h2 hv)

theorem one_crossing (h : Ranked S (fun _ => 1) A B m) (g : Ranked S (speed E) A B n)
    (hX : ∀ i, 0 < X i) (ha : 0 < a) (hab : a < b)
    (hz : value S A (fields E X a) - value S B (fields E X a) = 0) :
    0 < value S A (fields E X b) - value S B (fields E X b) := by
  have hb := ha.trans hab
  have step := along_path h g hX ha hb hab
  have p := h.positive (fields_pos E hX ha)
  have q := h.positive (fields_pos E hX hb)
  dsimp only at step
  rw [sub_eq_zero.mp hz,div_self p.ne',one_lt_div q] at step
  exact sub_pos.mpr step

end
end Theory.KitaevCut.Axes
