import CrowdingHeavy

/-!
# Uniform polynomial bounds on a smaller interval
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Crowding
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow Accum Drift Cascade
open scoped Topology Matrix.Norms.Operator
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

open scoped Real
variable {u v : Vec n} {x y w d g M : ℝ}

open Polynomial

variable {l : ℕ}

theorem ratio_limit (ht : 0 < t) (hu : Good (D t n) u (signed n t)) :
    Tendsto (fun k : ℕ => put t (bothStarts n k) / (growth n t)^(2*k))
      atTop (𝓝 (odds u * record (project u)^2)) := by
  refine (read_pairs ht hu).congr' (Eventually.of_forall fun k => ?_)
  simp only [pair_identity,← pow_mul,mul_comm k 2,growth,div_eq_inv_mul,inv_pow]

theorem sized_point (hn : 0 < n) (ht : 0 < t)
    (he : ∀ᶠ k in atTop, (l:ℝ)+1 < excess n k t) :
    ∀ᶠ k in atTop, Sized n k l t := by
  obtain ⟨u,hu⟩ := witness n ht
  let w := odds u * record (project u)^2
  have hw : 0 < w := mul_pos (odds_positive hn ht hu) (sq_pos_of_pos (start_pos ht hu))
  have hl := ratio_limit ht hu
  filter_upwards [he,eventually_positive hn ht hu,
    hl.eventually (Ioo_mem_nhds (half_lt_self hw) (show w < w+1 by linarith)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (w+1)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(w/2)))] with k ha hb hc hd hf
  rw [excess,lt_div_iff₀ hb] at ha
  have hp := pow_pos (growth_pos ht n) (2*k)
  have h1 := (lt_div_iff₀ hp).mp hc.1
  have h2 := (div_le_iff₀ hp).mp (hc.2.le.trans hd)
  have h3 := (div_le_iff₀ (half_pos hw)).mp hf
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right h3 hp.le,
    mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg k)],h2,ha.le⟩

theorem put_cont (P : ℕ[X]) : Continuous (fun t => put t P) :=
  P.continuous_eval₂ (Nat.castRingHom ℝ)

theorem closed_size (hn : 0 < n) (ha : 0 < a) (b : ℝ) (l k : ℕ) :
    IsClosed {t | t ∈ Icc a b ∧ Sized n k l t} := by
  have hg : ContinuousOn (fun t => growth n t ^ (2*k)) (Icc a b) :=
    fun t ht => ((growth_cont hn (ha.trans_le ht.1)).pow _).continuousWithinAt
  have hp := put_cont (bothStarts n k)
  have h1 := isClosed_Icc.isClosed_le hg (hp.const_mul (k:ℝ)).continuousOn
  have h2 := isClosed_Icc.isClosed_le hp.continuousOn (hg.const_mul (k:ℝ))
  have h3 := isClosed_le (hp.const_mul ((l:ℝ)+1))
    ((put_cont (chosenEmpty n k)).sub (put_cont (chosenSingle n k)))
  convert h1.inter (h2.inter h3) using 1
  ext
  simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Sized]
  tauto

theorem uniform (hn : 0 < n) (ha : 0 < a) (hb : a < b)
    (h : ∀ t ∈ Ioo a b, ∀ᶠ k in atTop, (l:ℝ)+1 < excess n k t) :
    ∃ x y, a < x ∧ x < y ∧ y < b ∧ ∀ᶠ k in atTop, ∀ t ∈ Icc x y, Sized n k l t := by
  let F := fun N : ℕ => ⋂ k, ⋂ (_ : N ≤ k), {t | t ∈ Icc a b ∧ Sized n k l t}
  have hF : ∀ N, IsClosed (F N) :=
    fun N => isClosed_iInter fun k => isClosed_iInter fun _ => closed_size hn ha b l k
  have hh : Ioo a b ⊆ ⋃ N, F N := by
    intro t ht
    obtain ⟨N,hN⟩ := eventually_atTop.mp (sized_point hn (ha.trans ht.1) (h t ht))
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
  have hq : ∀ t ∈ Ioo p q, ∀ k, N ≤ k → t ∈ Icc a b ∧ Sized n k l t :=
    fun _ ht => Set.mem_iInter₂.mp (interior_subset (hpq' ht) : _ ∈ F N)
  obtain ⟨d,hd,hdq⟩ := exists_between hpq
  obtain ⟨e,he,heq⟩ := exists_between hdq
  obtain ⟨x,hx,hxe⟩ := exists_between he
  obtain ⟨y,hy,hye⟩ := exists_between hxe
  refine ⟨x,y,((hq d ⟨hd,hdq⟩ N le_rfl).1.1).trans_lt hx,hy,
    hye.trans_le (hq e ⟨hd.trans he,heq⟩ N le_rfl).1.2,?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk
  exact fun t ht => (hq t ⟨(hd.trans hx).trans_le ht.1,ht.2.trans_lt (hye.trans heq)⟩ k hk).2

end
end Theory.KitaevCut.Crowding
