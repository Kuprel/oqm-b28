import PropagationCount

/-!
# A comparison allowing a sparse set of successes

For each left coupling and tolerance it suffices to find a positive
success fraction on arbitrarily long blocks. The fraction can be
arbitrarily small but must work for every nearby right coupling.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Theory.KitaevCut.Propagation
open Filter Matrix Join Set KitaevLimit _root_.Theory.KitaevCut.Localization Splice Descent Boundary
open scoped Topology Real
noncomputable section

variable {m n i j : ℕ} {a b r s t c d p K x y z k w h α : ℝ}

variable {R : ℚ → ℝ} {S : ℚ → ℚ → ℕ → ℝ}

def Frequent (R : ℚ → ℝ) (S : ℚ → ℚ → ℕ → ℝ) (d : ℝ) : Prop :=
  ∀ a : ℚ, 0 < (a:ℝ) → ∀ x : ℝ, 0 < x → ∃ y c : ℝ, 0 < y ∧ 0 < c ∧
    ∀ b : ℚ, (a:ℝ) < b → (b:ℝ)-a < d →
      ∀ N : ℕ, ∃ n ≥ N, ∃ m ≥ N, firstRoot n < a → (b:ℝ) < lastRoot n →
        m*c ≤ successes a b (R a) (S a b) x y n m

theorem frequency_of_single
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hR : ∀ a : ℚ, 0 < (a:ℝ) → R a ∈ Ioc 0 (a:ℝ))
    (h : ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) : Frequent R S d := by
  intro a ha x hx
  refine ⟨1,1,zero_lt_one,zero_lt_one,fun b hab _ N => ?_⟩
  rcases le_or_gt (a:ℝ) lastLimit with hl|hl
  · have hz := (limit_zero_iff ha).mp (limit_interior hp h ha hl)
    obtain ⟨M,hM⟩ := eventually_atTop.mp (saturated ha hz hx)
    refine ⟨max N M,le_max_left _ _,N,le_rfl,fun _ _ => ?_⟩
    have hv : ∀ j ≥ max N M, deficit a (R a) j ≤ x :=
      fun j hj => (hM j (by omega) _ ⟨(hR a ha).1.le,(hR a ha).2⟩).le
    rw [successes_full hv,mul_one]
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop N).and
    (lastRoot_tendsto.eventually (Iio_mem_nhds (hl.trans hab)))).exists
  exact ⟨n,hn,N,le_rfl,fun _ h' => False.elim (h'.not_ge (le_of_lt hn'))⟩

theorem single_iff_frequent
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hd : 0 < d)
    (hR : ∀ a : ℚ, 0 < (a:ℝ) → R a ∈ Ioc 0 (a:ℝ))
    (hS : ∀ a b : ℚ, 0 < (a:ℝ) → (a:ℝ) < b → ∀ n, S a b n ∈ Icc 0 (b:ℝ)) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔ Frequent R S d := by
  refine ⟨frequency_of_single hp hR,fun h => ?_⟩
  by_contra fail
  obtain ⟨a,ha,hpa,hh⟩ := fixed_rational hp fail hd
  have ha₀ := rootLimit_mem.1.trans_lt ha
  obtain ⟨z,hz,he⟩ := uniform_gap ha₀ hpa
  obtain ⟨hr,hr'⟩ := hR a ha₀
  obtain ⟨y,c,hy,hc,hb⟩ := h a ha₀ (z*R a) (mul_pos hz hr)
  obtain ⟨b,hab,hl,hg,hz'⟩ := hh (y^2*c) (by positivity)
  obtain ⟨N,hN⟩ := successes_sparse (a := (a:ℝ)) (r := R a)
    (x := z*R a) (ha₀.trans hab) (hS a b ha₀ hab) hy hz' (by
      filter_upwards [he] with n hn
      exact (lt_div_iff₀ hr).mp (hn (R a) ⟨hr,hr'⟩))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (firstRoot_tendsto.eventually (Iio_mem_nhds ha))
  obtain ⟨n,hn,m,hm,hs⟩ := hb b hab hg (max N M)
  exact (hN n (by omega) m (by omega)).not_ge
    (hs (hM n (by omega)) (hl.trans (lastLimit_lt n)))

theorem single_iff_homogeneous
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hd : 0 < d) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔
      Frequent (fun a => a) (fun _ b _ => b) d :=
  single_iff_frequent hp hd (fun _ ha => ⟨ha,le_rfl⟩)
    (fun _ _ ha hab _ => ⟨(ha.trans hab).le,le_rfl⟩)

theorem single_iff_one_coefficient
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (hd : 0 < d) (hr : 0 < r) :
    (∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) ↔
      Frequent (fun a => min r (a:ℝ)) (fun a _ _ => min r (a:ℝ)) d :=
  single_iff_frequent hp hd (fun _ ha => ⟨lt_min hr ha,min_le_right _ _⟩)
    (fun _ _ ha hab _ => ⟨(lt_min hr ha).le,(min_le_right _ _).trans hab.le⟩)

end
end Theory.KitaevCut.Propagation
