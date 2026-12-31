import PinRowIdle
import PinRowCharge

/-!
# Powers started at the empty configuration
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.PinRow
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def radius (n : ℕ) (t s : ℝ) := level n t - s^2
def empty (n : ℕ) : Vec n := Pi.single (vac n) 1
def steps (t : ℝ) (n k : ℕ) : Vec n := walk n t ^ k *ᵥ empty n

variable {u v : Vec n}

theorem layer_mode (ht : 0 < t) (hu : Good (D t n) u s) :
    layer n t *ᵥ u = radius n t s • u := by
  rw [eq_sub_of_add_eq' (scalar_identity ht n),sub_mulVec,smul_mulVec,one_mulVec,hu.sq,
    radius,sub_smul]

theorem radius_nonneg (ht : 0 < t) (hu : Good (D t n) u s) :
    0 ≤ radius n t s := by
  have h : 0 ≤ (layer n t *ᵥ u) (vac n) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (layer_nonneg ht.le _ j) (hu.nonneg j)
  rw [layer_mode ht hu,Pi.smul_apply,smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_left h (hu.pos (site ht _).neg (site ht _).conn _)

theorem layer_fixed (ht : 0 < t) (hv : layer n t *ᵥ v = radius n t s • v) :
    (D t n * D t n) *ᵥ v = s^2 • v := by
  have h := congrArg (fun A : Mat n => A *ᵥ v) (scalar_identity ht n)
  rw [add_mulVec,smul_mulVec,one_mulVec,hv,radius,sub_smul] at h
  exact add_right_cancel (h.trans (by abel : level n t • v =
    s^2 • v + (level n t • v - s^2 • v)))

theorem ground_line (ht : 0 < t) (hu : Good (D t n) u s)
    (hv : (D t n * D t n) *ᵥ v = s^2 • v) :
    v = (u ⬝ᵥ v) • u := by
  have st := site ht n
  have hp := hu.pos st.neg st.conn
  obtain ⟨x,_,hx⟩ := exists_min_image univ (fun i => v i / u i) univ_nonempty
  let c := v x / u x
  have h : v - c • u = 0 := by
    by_contra hh
    have h₁ : ∀ i, 0 ≤ (v - c • u) i := by
      intro i
      exact sub_nonneg.mpr ((le_div_iff₀ (hp i)).mp (hx i (mem_univ _)))
    have h₂ : (D t n * D t n) *ᵥ (v - c • u) = s^2 • (v - c • u) := by
      rw [mulVec_sub,hv,mulVec_smul,hu.sq,smul_sub,smul_comm]
    have h₃ := pos_of_nonneg st.neg st.conn h₁ hh h₂ x
    simp [c,div_mul_cancel₀ _ (hp x).ne'] at h₃
  rw [sub_eq_zero.mp h,dotProduct_smul,smul_eq_mul,hu.unit,mul_one]

theorem preserved {M : Mat n} (hm : Mᵀ = M) (he : M *ᵥ u = u) (k : ℕ) :
    u ⬝ᵥ (M^k *ᵥ v) = u ⬝ᵥ v := by
  induction k with
  | zero => rw [pow_zero,one_mulVec]
  | succ k ih => rw [pow_succ',← mulVec_mulVec,symm_dot hm,he,ih]

theorem end_projection (ht : 0 < t) (hu : Good (D t n) u s) (x : Vec n) :
    endVec (stay (layer n t) (radius n t s)) x = (u ⬝ᵥ x) • u := by
  have hp := hu.pos (site ht n).neg (site ht n).conn
  have hc := radius_nonneg ht hu
  have he := layer_mode ht hu
  have hf := (stay_iff hc).mpr he
  have hn := layer_nonneg (n:=n) ht.le
  have hq := stay_nonneg hn hc
  have hs := layer_symm ht n
  have hm := stay_symm hs (radius n t s)
  have hg := layer_fixed ht (stay_fixed hp hn hs he hc (endVec_fixed hp hq hm hf x))
  have hh := (show Continuous (fun v : Vec n => u ⬝ᵥ v) from
    continuous_const.dotProduct continuous_id).tendsto (endVec (stay (layer n t) (radius n t s)) x)
  rw [ground_line ht hu hg]
  congr 1
  apply tendsto_nhds_unique (hh.comp (tendsto_even hp hq hm hf x))
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards with k
  exact (preserved hm hf (v := x) (2*k)).symm

theorem limit_steps (ht : 0 < t) (hu : Good (D t n) u s) :
    Tendsto (fun k : ℕ => ((1+radius n t s)⁻¹ ^ (2*k)) • steps t n (2*k))
      atTop (𝓝 (u (vac n) • u)) := by
  have hc := radius_nonneg ht hu
  have h := tendsto_even (hu.pos (site ht n).neg (site ht n).conn)
    (stay_nonneg (layer_nonneg ht.le) hc) (stay_symm (layer_symm ht n) _)
    ((stay_iff hc).mpr (layer_mode ht hu)) (empty n)
  rw [end_projection ht hu] at h
  simpa only [empty,dotProduct_single,mul_one,stay,smul_pow,smul_mulVec,steps,walk] using h

end
end Theory.KitaevCut.PinRow
