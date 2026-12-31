import PairDecayIndividual
import ClusterReturn

/-!
# A uniform lower bound on excess and upper bounds on individual coefficients
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.LinearCount
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade Crowding PairDecay
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
open Polynomial MeasureTheory

variable {x y w d g M : ℝ} {l : ℕ}

def surplus (n k l : ℕ) (t : ℝ) : ℝ :=
  put t (chosenEmpty n k) - put t (chosenSingle n k) - (l:ℝ) * put t (bothStarts n k)

def Control (n k l : ℕ) (M t : ℝ) : Prop :=
  (growth n t)^(2*k) ≤ M * surplus n k l t ∧ Limited n k M t

theorem control_point (hn : 0 < n) (ht : 0 < t)
    (he : ∀ᶠ k in atTop, (l:ℝ)+1 < excess n k t) :
    ∃ N : ℕ, ∀ k ≥ N, Control n k l (N+1) t := by
  obtain ⟨u,hu⟩ := witness n ht
  let w := odds u * record (project u)^2
  have hw : 0 < w := mul_pos (odds_positive hn ht hu) (sq_pos_of_pos (start_pos ht hu))
  have hl := ratio_limit ht hu
  obtain ⟨B,hB⟩ := PairDecay.eventual hn ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and ((eventually_positive hn ht hu).and
    ((hl.eventually (lt_mem_nhds (half_lt_self hw))).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(w/2)))).and
      (eventually_ge_atTop (B+1))))))
  refine ⟨N,fun k hk => ?_⟩
  obtain ⟨ha,hb,hc,_⟩ := hN k hk
  obtain ⟨hf,hd⟩ := (hN N le_rfl).2.2.2
  rw [excess,lt_div_iff₀ hb] at ha
  have hp := pow_pos (growth_pos ht n) (2*k)
  have h1 := (lt_div_iff₀ hp).mp hc
  have h3 := (div_le_iff₀ (half_pos hw)).mp hf
  constructor
  · have h4 : put t (bothStarts n k) ≤ surplus n k l t := by
      unfold surplus
      linarith only [ha]
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (N:ℝ)+1)
    linarith only [mul_le_mul_of_nonneg_right h3 hp.le,
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg N),hb,h5]
  intro i
  apply (hB k (by omega) i).trans (mul_le_mul_of_nonneg_right _ hp.le)
  exact (Nat.cast_le.mpr (show B ≤ N by omega)).trans (by linarith)

theorem closed_control (hn : 0 < n) (ha : 0 < a) (b M : ℝ) (l k : ℕ) :
    IsClosed {t | t ∈ Icc a b ∧ Control n k l M t} := by
  have hg : ContinuousOn (fun t => growth n t ^ (2*k)) (Icc a b) :=
    fun t ht => ((growth_cont hn (ha.trans_le ht.1)).pow _).continuousWithinAt
  have hu : Continuous (surplus n k l) :=
    ((put_cont _).sub (put_cont _)).sub ((put_cont _).const_mul _)
  have h1 := isClosed_Icc.isClosed_le hg (hu.const_mul M).continuousOn
  have h2 : IsClosed (⋂ i : ℕ, {t | t ∈ Icc a b ∧ Real.sqrt k *
      PairDecay.amplitude (chosenEmpty n k) (chosenSingle n k) i t ≤ M * (growth n t)^(2*k)}) := by
    apply isClosed_iInter
    intro i
    refine isClosed_Icc.isClosed_le ?_ (hg.const_mul M)
    unfold PairDecay.amplitude
    fun_prop
  convert h1.inter h2 using 1
  ext t
  simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,Control,Limited]
  exact ⟨fun ⟨ht,hs,he⟩ => ⟨⟨ht,hs⟩,fun i => ⟨ht,he i⟩⟩,
    fun ⟨⟨ht,hs⟩,he⟩ => ⟨ht,hs,fun i => (he i).2⟩⟩

theorem uniform (hn : 0 < n) (ha : 0 < a) (hb : a < b)
    (h : ∀ t ∈ Ioo a b, ∀ᶠ k in atTop, (l:ℝ)+1 < excess n k t) :
    ∃ x y M, a < x ∧ x < y ∧ y < b ∧ 0 < M ∧
      ∀ᶠ k in atTop, ∀ t ∈ Icc x y, Control n k l M t := by
  let F := fun N : ℕ => ⋂ k, ⋂ (_ : N ≤ k), {t | t ∈ Icc a b ∧ Control n k l (N+1) t}
  have hF : ∀ N, IsClosed (F N) :=
    fun N => isClosed_iInter fun k => isClosed_iInter fun _ => closed_control hn ha b (N+1) l k
  have hh : Ioo a b ⊆ ⋃ N, F N := by
    intro t ht
    obtain ⟨N,hN⟩ := control_point hn (ha.trans ht.1) (h t ht)
    exact Set.mem_iUnion.mpr ⟨N,Set.mem_iInter₂.mpr fun k hk =>
      ⟨⟨ht.1.le,ht.2.le⟩,hN k hk⟩⟩
  have hn' : ∃ N, (interior (F N)).Nonempty := by
    by_contra! h'
    have he := interior_iUnion_of_isClosed hF (fun N => by
      rw [IsNowhereDense,(hF N).closure_eq]; exact h' N)
    have hle := interior_mono hh
    rw [he,isOpen_Ioo.interior_eq] at hle
    obtain ⟨t,ht⟩ := exists_between hb
    exact hle ht
  obtain ⟨N,hN⟩ := hn'
  obtain ⟨p,q,hpq,hpq'⟩ := isOpen_interior.exists_Ioo_subset hN
  have hq : ∀ t ∈ Ioo p q, ∀ k, N ≤ k → t ∈ Icc a b ∧ Control n k l (N+1) t :=
    fun _ ht => Set.mem_iInter₂.mp (interior_subset (hpq' ht) : _ ∈ F N)
  obtain ⟨d,hd,hdq⟩ := exists_between hpq
  obtain ⟨e,he,heq⟩ := exists_between hdq
  obtain ⟨x,hx,hxe⟩ := exists_between he
  obtain ⟨y,hy,hye⟩ := exists_between hxe
  refine ⟨x,y,(N:ℝ)+1,((hq d ⟨hd,hdq⟩ N le_rfl).1.1).trans_lt hx,hy,
    hye.trans_le (hq e ⟨hd.trans he,heq⟩ N le_rfl).1.2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk
  exact fun t ht => (hq t ⟨(hd.trans hx).trans_le ht.1,ht.2.trans_lt (hye.trans heq)⟩ k hk).2

end
end Theory.KitaevCut.LinearCount
