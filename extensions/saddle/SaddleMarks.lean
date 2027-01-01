import SaddleExterior

/-!
# Two centered path vectors with an area bound
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Saddle
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {x y w d g M : ℝ} {l : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {u v : Vec n} {θ : ℝ}

def enter (n : ℕ) (t θ : ℝ) := turn n t θ • select n t θ
def track (n : ℕ) (t θ : ℝ) (k : ℕ) := turn n t θ ^ k • paths n t θ k
def tagged (n : ℕ) (t θ : ℝ) (k : ℕ) := turn n t θ ^ k • labelled n t θ k

theorem track_next (n : ℕ) (t θ : ℝ) (k : ℕ) :
    track n t θ (k+1) = frequency n t θ *ᵥ track n t θ k := by
  rw [track,track,frequency,paths_step,smul_mulVec,mulVec_smul,smul_smul,pow_succ']

theorem track_eq (n : ℕ) (t θ : ℝ) (k : ℕ) :
    track n t θ k = frequency n t θ ^ k *ᵥ (1 : CVec n) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mulVec]
    funext i
    simp [track,paths,normalized,half]
  | succ k ih => rw [track_next,ih,mulVec_mulVec,pow_succ']

theorem tagged_next (n : ℕ) (t θ : ℝ) (k : ℕ) :
    tagged n t θ (k+1) =
      frequency n t θ *ᵥ tagged n t θ k + enter n t θ *ᵥ track n t θ k := by
  simp only [tagged,frequency,enter,track,labelled_step,smul_mulVec,mulVec_smul,smul_smul,
    pow_succ',smul_add]
  rw [mul_comm (turn n t θ)]

theorem wedge_bound (hn : 0 < n) (ht : 0 < t) :
    ∃ M : ℝ, ∀ k : ℕ, ∀ θ : ℝ, |θ| ≤ π →
      ‖wedge (track n t θ k) (tagged n t θ k)‖ ≤ M := by
  obtain ⟨u,hu⟩ := witness n ht
  have hpos := hu.pos (site ht n).neg (site ht n).conn
  obtain ⟨hp,ho⟩ := plain_ready ht hu
  obtain ⟨δ,hδ,hq⟩ := phase_loss hn ht
  obtain ⟨A,hA,ha⟩ := bounded hpos (fun _ => 1)
  obtain ⟨c,R,B,hc,hR,hB,h⟩ := simultaneous hp hpos ho hA hδ (show 0 < π^2 by positivity)
  refine ⟨‖B • project u‖,fun k θ hθ => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h _ (sq_nonneg θ) (sq_le_sq.mpr (hθ.trans (le_abs_self _)))
  have hb : Dom u A (paths n t θ 0) := by
    intro i
    simpa [paths,normalized,half] using ha i
  have hw : labelled n t θ 0 = 0 := by
    funext i; simp [labelled,normalized,pick]
  have he := (h₃ _ _ _ _ (phase_control ht n θ) (select_control ht n θ)
    (hq θ hθ) hb hw (paths_step n t θ) (labelled_step n t θ) k).2
  rw [track,tagged,wedge_scale,norm_smul,norm_pow,norm_pow,turn_norm,one_pow,one_pow,one_mul]
  apply norm_le
  have hf : B*(1-c*θ^2)^k ≤ B := mul_le_of_le_one_right hB.le
    (pow_le_one₀ (le_trans (by norm_num) h₁) h₂)
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,project,vecMulVec_apply,← mul_assoc]
  exact area_mono hpos he hf i j

end
end Theory.KitaevCut.Saddle
