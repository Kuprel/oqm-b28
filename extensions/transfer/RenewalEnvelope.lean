import RenewalTransfer

/-!
# Envelope estimates for runs, projections and single shifts

These bounds use only a radius above one. They are for proving
finiteness and do not enter the Newton constants.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Transfer
open Filter Topology Finset Galerkin
noncomputable section

variable {p : ℝ} {F H : Series → Series}

theorem Control.ident (p : ℝ) : Control p (fun u => u) :=
  ⟨1,by norm_num,by intro u c _ hb; simpa only [one_mul]⟩

theorem Control.comp (hf : Control p F) (hh : Control p H) :
    Control p (fun u => F (H u)) := by
  obtain ⟨K,hk,hf⟩ := hf
  obtain ⟨L,hl,hh⟩ := hh
  refine ⟨K*L,mul_nonneg hk hl,?_⟩
  intro u c hc hu
  rw [mul_assoc]
  exact hf (mul_nonneg hl hc) (hh hc hu)

theorem Control.add (hf : Control p F) (hh : Control p H) (hp : 0 ≤ p) :
    Control p (fun u => F u + H u) := by
  obtain ⟨K,hk,hf⟩ := hf
  obtain ⟨L,hl,hh⟩ := hh
  refine ⟨K+L,add_nonneg hk hl,?_⟩
  intro u c hc hu n
  apply le_trans (mul_le_mul_of_nonneg_left (size_add ..) (pow_nonneg hp _))
  rw [_root_.mul_add,_root_.add_mul]
  exact add_le_add (hf hc hu n) (hh hc hu n)

theorem Control.sub (hf : Control p F) (hh : Control p H) (hp : 0 ≤ p) :
    Control p (fun u => F u - H u) := by
  obtain ⟨K,hk,hf⟩ := hf
  obtain ⟨L,hl,hh⟩ := hh
  refine ⟨K+L,add_nonneg hk hl,?_⟩
  intro u c hc hu n
  apply le_trans (mul_le_mul_of_nonneg_left (size_sub ..) (pow_nonneg hp _))
  rw [_root_.mul_add,_root_.add_mul]
  exact add_le_add (hf hc hu n) (hh hc hu n)

theorem Control.smul (hf : Control p F) (t : ℝ) :
    Control p (fun u => t • F u) := by
  obtain ⟨K,hk,hf⟩ := hf
  refine ⟨|t| * K,mul_nonneg (abs_nonneg _) hk,?_⟩
  intro u c hc hu n
  rw [size_smul,mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf hc hu n) (abs_nonneg _)

theorem Control.shorten (hp : 1 < p) (h : ∀ u n, size n (F u) ≤ size (n+1) u) :
    Control p F := by
  have h0 : 0 ≤ p := by linarith
  refine ⟨1,by norm_num,?_⟩
  intro u c _ hu n
  rw [one_mul]
  exact (mul_le_mul (pow_le_pow_right₀ hp.le (Nat.le_succ _)) (h _ _)
    (size_nonneg _ _) (pow_nonneg h0 _)).trans (hu (n+1))

theorem Control.tail (hp : 1 < p) : Control p (tailAt true) := by
  apply shorten hp
  intro u n
  refine Real.sqrt_le_sqrt ?_
  rw [mass_succ]
  exact le_add_of_nonneg_left (mass_nonneg ..)

theorem Control.last (hp : 1 < p) : Control p stripRight := by
  apply shorten hp
  intro u n
  refine Real.sqrt_le_sqrt ?_
  rw [mass_last]
  exact le_add_of_nonneg_left (mass_nonneg ..)

theorem Control.project (hp : 0 ≤ p) : Control p proj := by
  refine ⟨1,by norm_num,?_⟩
  intro u c _ hu n
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_left (size_proj ..) (pow_nonneg hp n)).trans (hu n)

theorem Control.runs (hp : 1 < p) (op : ℕ → Series → Series)
    (h : ∀ k u n, size n (op k u) ≤ size (n+k) u) : Control p (run op) := by
  have hp0 : 0 < p := by linarith
  have hi : 0 ≤ p⁻¹ := by positivity
  have ht : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hs := summable_geometric_of_lt_one hi ht
  refine ⟨∑' k : ℕ, (p⁻¹)^k, tsum_nonneg (fun _ => by positivity),?_⟩
  intro u c hc hb n
  have hd : Decays u := ⟨p⁻¹,c,hi,ht,hc,hb.size_le hp⟩
  have lim : Tendsto (fun j => ∑ k ∈ range j, op k u) atTop (𝓝 (run op u)) := by
    rw [tendsto_pi_nhds]
    intro w
    simp only [Finset.sum_apply,run]
    exact (run_summable hd (fun k => h k u) w).hasSum.tendsto_sum_nat
  apply le_of_tendsto (((continuous_size n).continuousAt.tendsto.comp lim).const_mul (p^n))
  apply Eventually.of_forall
  intro j
  have hj := hs.sum_le_tsum (range j) (fun i _ => pow_nonneg hi i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hj hc)
  simp only [Function.comp_apply]
  apply le_trans (mul_le_mul_of_nonneg_left (size_sum ..) (pow_nonneg hp0.le _))
  rw [Finset.mul_sum,Finset.sum_mul]
  apply sum_le_sum
  intro k _
  apply le_trans (mul_le_mul_of_nonneg_left (h k u n) (pow_nonneg hp0.le _))
  rw [inv_pow,← div_eq_inv_mul,le_div_iff₀ (pow_pos hp0 _)]
  rw [mul_right_comm,← pow_add]
  exact hb _

theorem Control.front (hp : 1 < p) : Control p leftRun :=
  runs hp _ (fun k u n => size_front n u k)

theorem Control.back (hp : 1 < p) (e : ℝ) : Control p (rightRun e) := by
  have h0 : 0 ≤ p := by linarith
  exact ((project h0).smul 2).add
    ((runs hp Renewal.back (fun k u n => size_back n u k)).smul e) h0

end
end Theory.KitaevCut.Renewal.Transfer
