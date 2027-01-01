import SaddleMarks

/-!
# Removing the first few positions of the distinguished mark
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

def slice (n : ℕ) (t θ : ℝ) (l k : ℕ) :=
  push ((frequency n t θ)^l) (wedge (track n t θ (k-l)) (tagged n t θ (k-l)))

def slot (n : ℕ) (t θ : ℝ) (l k : ℕ) :=
  frequency n t θ ^ l *ᵥ enter n t θ *ᵥ track n t θ (k-(l+1))

theorem slice_zero (n k : ℕ) (t θ : ℝ) :
    slice n t θ 0 k = wedge (track n t θ k) (tagged n t θ k) := by
  rw [slice,pow_zero,Nat.sub_zero,push_wedge,one_mulVec,one_mulVec]

theorem propagate (n : ℕ) (t θ : ℝ) (hl : l ≤ k) :
    frequency n t θ ^ l *ᵥ track n t θ (k-l) = track n t θ k := by
  rw [track_eq,track_eq,mulVec_mulVec,← pow_add,Nat.add_sub_of_le hl]

theorem strip (n : ℕ) (t θ : ℝ) (hl : l < k) :
    slice n t θ l k - slice n t θ (l+1) k =
      wedge (track n t θ k) (slot n t θ l k) := by
  rw [slice,slice,push_wedge,push_wedge,propagate _ _ _ hl.le,propagate _ _ _ hl,
    show k-l = k-(l+1)+1 by omega,tagged_next,mulVec_add,mulVec_mulVec
      (tagged n t θ (k-(l+1))),← pow_succ,wedge_add,add_sub_cancel_left,slot]

theorem zero_turn (n : ℕ) (t : ℝ) : turn n t 0 = 1 := by
  simp [turn,PairDecay.ray]

theorem freq_zero (n : ℕ) (t : ℝ) : frequency n t 0 = phase n t 0 := by
  rw [frequency,zero_turn,one_smul]

theorem freq_cont (n : ℕ) (t : ℝ) : Continuous (frequency n t) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [frequency,Matrix.smul_apply,smul_eq_mul,turn,phase,mix,PairDecay.ray]
  fun_prop

theorem enter_cont (n : ℕ) (t : ℝ) : Continuous (enter n t) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [enter,Matrix.smul_apply,smul_eq_mul,turn,select,PairDecay.ray]
  fun_prop

theorem small_slice (hn : 0 < n) (ht : 0 < t) (y : ℝ) :
    Small (fun l k => slice n t (angle y k) l k) := by
  obtain ⟨M,hM⟩ := wedge_bound hn ht
  have hU := ((freq_cont n t).tendsto 0).comp (angle_cont y)
  rw [freq_zero] at hU
  apply small_push (M:=M) hU (base_limit ht n) (fun _ _ => base_kills _ _ _ _)
  intro l
  have ha : Tendsto (fun k => |angle y k|) atTop (𝓝 0) := by
    simpa using (angle_cont y).abs
  filter_upwards [ha.eventually (ge_mem_nhds Real.pi_pos)] with k hk
  exact hM _ _ hk

end
end Theory.KitaevCut.Saddle
