import HitRadius

/-!
# Exact total weight of first returns
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Hit
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}

theorem f_mono (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 0 ≤ b) (n : ℕ) :
    Monotone (f α b n) := fun _ _ h => first_mono ha hb n h _

theorem limit_formula (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 1 ≤ b)
    (hr : b * root α n ≤ 1) (h : Tendsto (series α b n) atTop (𝓝 K)) :
    ∃ L, Tendsto (f α b n) atTop (𝓝 L) ∧ K = 1 + K * L := by
  let L := ⨆ k, f α b n k
  have hb' := zero_le_one.trans hb
  have hL : Tendsto (f α b n) atTop (𝓝 L) :=
    tendsto_atTop_ciSup (f_mono ha hb' n)
      ⟨1,by rintro _ ⟨i,rfl⟩;exact (radius ha hb).1 hr i⟩
  refine ⟨L,hL,le_antisymm ?_ ?_⟩
  · exact le_of_tendsto_of_tendsto (h.comp (tendsto_add_atTop_nat 1))
      (tendsto_const_nhds.add (h.mul hL)) (Eventually.of_forall (renewal_upper ha hb' n))
  have ht : Tendsto (fun k : ℕ => k+k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => (show k ≤ k+k+1 by omega)) tendsto_id
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.add (h.mul hL)) (h.comp ht)
    (Eventually.of_forall (fun k => renewal_lower ha hb' n k k))

theorem total (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    Tendsto (f α 1 n) atTop (𝓝 (1-(1-2*α)^2)) := by
  obtain ⟨L,hL,he⟩ := limit_formula ha (le_refl (1:ℝ)) (by simpa using root_le_one ha n)
    (probability_lim ha n)
  have hr : 0 < 1-2*α := by linarith [ha.2]
  field_simp at he
  rwa [show 1-(1-2*α)^2=L by linarith only [he]]

theorem total_le (ha : α ∈ Ioo (0:ℝ) (1/2)) (n k : ℕ) :
    f α 1 n k ≤ 1-(1-2*α)^2 :=
  ge_of_tendsto (total ha n) (eventually_atTop.2 ⟨k,fun _ h => f_mono ha zero_le_one n h⟩)

theorem critical (ha : α ∈ Ioo (0:ℝ) (1/2)) (hb : 1 ≤ b)
    (hr : b * root α n = 1) : Tendsto (f α b n) atTop (𝓝 1) := by
  let L := ⨆ k, f α b n k
  have hp := (radius ha hb).1 hr.le
  have hu : BddAbove (Set.range (f α b n)) := ⟨1,by rintro _ ⟨i,rfl⟩;exact hp i⟩
  have hL : Tendsto (f α b n) atTop (𝓝 L) :=
    tendsto_atTop_ciSup (f_mono ha (zero_le_one.trans hb) n) hu
  have he : L = 1 := by
    apply le_antisymm (ciSup_le hp)
    by_contra! hl
    exact (strict_iff ha hb |>.mpr ⟨L,hl,fun i => le_ciSup hu i⟩).ne hr
  rwa [← he]

end
end Theory.KitaevPauli.Ring.Hit
