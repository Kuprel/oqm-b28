import LogRatioScalar

/-!
# A minimum argument with two forward neighbors
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LogRatio
open Matrix Finset Set
open scoped Topology
noncomputable section

variable {m n i j k : ℕ} {a b r s t c p q K h z : ℝ}

variable {X : Type}

def drift (n : ℕ) (E : ℕ → X → X) (Q : ℕ → X → ℝ) (f : X → ℝ) (x : X) :=
  ∑ j ∈ range n, Q j x * (f (E j x) - f x)

variable {E : ℕ → X → X} {Q : ℕ → X → ℝ}

theorem drift_combine (f g v : X → ℝ) (x : X) :
    drift n E Q (fun z => f z + (g z + v z) / 7) x =
      drift n E Q f x + (drift n E Q g x + drift n E Q v x) / 7 := by
  unfold drift
  rw [← sum_add_distrib, sum_div, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

def Major (z : ℝ) (n : ℕ) (E : ℕ → X → X) (Q : ℕ → X → ℝ) (i : ℕ) (f : X → ℝ) : Prop :=
  (∀ x, f x ≤ 49*z) ∧
  ∀ x, drift n E Q f x ≤ speed z * (f x + 21*z) - 21*z * Q i x

theorem floor_bound [Fintype X] (hz : 1 ≤ z) (nn : ∀ j x, 0 ≤ Q j x) (f : X → ℝ)
    (hf : ∀ x, drift n E Q f x ≤ speed z * (f x + 21*z) - 21*z * Q i x) (x : X) :
    -21*z ≤ f x := by
  obtain ⟨y,_,hy⟩ := exists_min_image univ f ⟨x,mem_univ x⟩
  have h0 : 0 ≤ drift n E Q f y := by
    exact sum_nonneg fun j _ => mul_nonneg (nn j y) (sub_nonneg.mpr (hy _ (mem_univ _)))
  have h1 : 0 ≤ speed z * (f y + 21*z) := by
    linarith only [h0, hf y, mul_nonneg (show 0 ≤ 21*z by linarith) (nn i y)]
  have h2 := nonneg_of_mul_nonneg_right h1 (speed_pos z)
  linarith only [h2, hy x (mem_univ _)]

theorem major_step [Fintype X] (hz : 1 ≤ z) (nn : ∀ j x, 0 ≤ Q j x)
    {f : X → ℝ} (flip : ∀ x, f (E i x) = - f x)
    (local_estimate : ∀ x, drift n E Q f x ≤ speed z * (f x + 15*z) -
        21*z * Q i x + 3*z * Q (i+1) x + 3*z * Q (i+2) x)
    (next : ∃ g, Major z n E Q (i+1) g) (second : ∃ g, Major z n E Q (i+2) g) :
    (∀ x, f x ≤ 35*z) ∧ ∃ g, Major z n E Q i g := by
  obtain ⟨g,hg,hg'⟩ := next
  obtain ⟨v,hv,hv'⟩ := second
  let F := fun x => f x + (g x + v x) / 7
  have hF (x : X) : drift n E Q F x ≤ speed z * (F x + 21*z) - 21*z * Q i x := by
    unfold F
    rw [drift_combine]
    linarith only [local_estimate x, hg' x, hv' x]
  have floor (x : X) : -35*z ≤ f x := by
    have h := floor_bound hz nn F hF x
    unfold F at h
    linarith only [h,hg x,hv x]
  have cap (x : X) : f x ≤ 35*z := by
    have h := floor (E i x)
    rw [flip] at h
    linarith only [h]
  exact ⟨cap,F,fun x => by unfold F; linarith only [cap x,hg x,hv x],hF⟩

theorem log_control [Fintype X] (hz : 1 ≤ z) (nn : ∀ j x, 0 ≤ Q j x)
    (tail : ∀ j, n ≤ j → ∀ x, Q j x = 0)
    (f : ℕ → X → ℝ) (flip : ∀ j, j < n → ∀ x, f j (E j x) = - f j x)
    (bound : ∀ j, j < n → ∀ x, drift n E Q (f j) x ≤ speed z * (f j x + 15*z) -
        21*z * Q j x + 3*z * Q (j+1) x + 3*z * Q (j+2) x) (hi : i < n) (x : X) :
    f i x ≤ 35*z := by
  have aux (l j : ℕ) (hl : n ≤ j+l) : ∃ g, Major z n E Q j g := by
    induction l generalizing j with
    | zero =>
      refine ⟨fun _ => 0, fun _ => by linarith, fun y => ?_⟩
      simp [drift,tail j (by omega)]
      have := speed_pos z
      have hz' : 0 < z := by linarith
      positivity
    | succ l ih =>
      by_cases hj : j < n
      · exact (major_step hz nn (flip j hj) (bound j hj) (ih (j+1) (by omega))
          (ih (j+2) (by omega))).2
      · exact ih j (by omega)
  exact (major_step hz nn (flip i hi) (bound i hi)
    (aux n (i+1) (by omega)) (aux n (i+2) (by omega))).1 x

end
end Theory.KitaevCut.LogRatio
