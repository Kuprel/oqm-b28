import ReachOrder

/-!
# Positive Fourier transforms at the two ends and in the ground state
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Reach
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x y u : Vec n}

theorem fourier_limit (f : ℕ → Vec n) (hf : ∀ j, Fourier (f j))
    (h : Tendsto f atTop (𝓝 x)) : Fourier x := by
  induction n with
  | zero =>
    have e := tendsto_pi_nhds.mp h (vac 0)
    exact ge_of_tendsto' e hf
  | succ n ih =>
    have a : Tendsto (fun j => kept (f j)) atTop (𝓝 (kept x)) :=
      tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mp h (Sum.inl i))
    have b : Tendsto (fun j => added (f j)) atTop (𝓝 (added x)) :=
      tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mp h (Sum.inr i))
    exact (split_iff _).mpr ⟨ih _ (fun j => ((split_iff _).mp (hf j)).1) (a.add b),
      ih _ (fun j => ((split_iff _).mp (hf j)).2) (a.sub b)⟩

theorem ground_cone (ht : 0 < t) (hu : Good (D t n) u 0) : Cone u := by
  have hc := scale_pos ht n
  have hp := free_pos ht hu
  have hx : Fourier ((u ⬝ᵥ free n) • u) :=
    fourier_limit _ (fun j => (Fourier_vector ht.le n (2*j)).scale
      (pow_nonneg (inv_nonneg.mpr hc.le) _)) (free_limit ht hu)
  have he := hx.scale (inv_nonneg.mpr hp.le)
  rw [inv_smul_smul₀ hp.ne'] at he
  exact ⟨hu.nonneg,he⟩

theorem empty_cone (n : ℕ) : Cone (PinRow.empty n) := by
  constructor
  · intro i
    simp [PinRow.empty,Pi.single_apply]
    split <;> norm_num
  · induction n with
    | zero =>
      change 0 ≤ PinRow.empty 0 (vac 0)
      simp [PinRow.empty]
    | succ n ih =>
      have ea (i : Cube (n+1)) : PinRow.empty (n+1) i = if i = vac (n+1) then 1 else 0 := by
        rw [PinRow.empty,Pi.single_apply]
      have ha : kept (PinRow.empty (n+1)) = PinRow.empty n := by
        funext i
        change PinRow.empty (n+1) (Sum.inl i) = _
        refine (ea _).trans ?_
        rw [PinRow.empty,Pi.single_apply]
        have he : ((Sum.inl i : Cube (n+1)) = vac (n+1)) ↔ (i = vac n) :=
          @Sum.inl.inj_iff (Cube n) (Cube n) i (vac n)
        have H {p q : Prop} (dp : Decidable p) (dq : Decidable q) (h : p ↔ q) :
            @ite ℝ p dp 1 0 = @ite ℝ q dq 1 0 := by
          cases propext h
          exact congrArg (fun d => @ite ℝ p d 1 0) (Subsingleton.elim _ _)
        exact H _ _ he
      have hb : added (PinRow.empty (n+1)) = 0 := by
        funext i
        change PinRow.empty (n+1) (Sum.inr i) = _
        refine (ea _).trans ?_
        simp [vac]
      rw [split_iff,ha,hb,add_zero,sub_zero]
      exact ⟨ih,ih⟩

theorem walk_pos (ht : 0 < t) (hx : 0 ≤ x) : 0 ≤ walk n t *ᵥ x := by
  rw [walk,add_mulVec,one_mulVec]
  refine add_nonneg hx ?_
  exact fun i => Finset.sum_nonneg fun j _ => mul_nonneg (layer_nonneg ht.le i j) (hx j)

theorem step_succ (n k : ℕ) (t : ℝ) :
    steps t n (k+1) = walk n t *ᵥ steps t n k := by
  rw [steps,pow_succ',← mulVec_mulVec,steps]

theorem steps_cone (ht : 0 < t) (n k : ℕ) : Cone (steps t n k) := by
  induction k with
  | zero => rw [steps,pow_zero,one_mulVec];exact empty_cone _
  | succ k ih =>
    rw [step_succ]
    exact ⟨walk_pos ht ih.1,Fourier_walk ih.2 ht.le⟩

theorem Under.step (h : Under x y) (ht : 0 < t) :
    Under (walk n t *ᵥ x) (walk n t *ᵥ y) := by
  unfold Under
  rw [← mulVec_add,← mulVec_sub]
  exact ⟨walk_pos ht h.1,Fourier_walk h.2.1 ht.le,Fourier_walk h.2.2 ht.le⟩

theorem Under.normalized (h : Under x u) (ht : 0 < t) (hu : Good (D t n) u 0) :
    Under ((scale n t)⁻¹ • (walk n t *ᵥ x)) u := by
  have e := h.step ht
  have hc := scale_pos ht n
  rw [mode ht hu] at e
  have hp := e.2.1.scale (inv_nonneg.mpr hc.le)
  have hm := e.2.2.scale (inv_nonneg.mpr hc.le)
  rw [smul_add,inv_smul_smul₀ hc.ne'] at hp
  rw [smul_sub,inv_smul_smul₀ hc.ne'] at hm
  exact ⟨smul_nonneg (inv_nonneg.mpr hc.le) e.1,hp,hm⟩

end
end Theory.KitaevCut.Reach
