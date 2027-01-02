import ReboundSingleton

/-! The relative probability rate must increase at some successive lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevPauli.Ring.Rebound
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Duo FirstHit
open Untouched
open LightWalk Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k l : ℕ} {u v : Config n}
variable {a b c d r s t z y w h p q α β : ℝ}

def rises (s t : ℝ) (n j : ℕ) : Prop :=
  (dropAt s n j / dropAt t n j)^(j+2) <
    (dropAt s n (j+1) / dropAt t n (j+1))^(j+1)

theorem propagate (hs : 0 < s) (ht : 0 < t) (hb : 0 < b)
    (h₀ : dropAt s n i ≤ b^(i+1)*dropAt t n i) (hne : ∀ j ≥ i, ¬rises s t n j) :
    ∀ j ≥ i, dropAt s n j ≤ b^(j+1)*dropAt t n j := by
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact h₀
  | succ j hj ih =>
    have h := le_of_not_gt (hne j hj)
    have hd := (div_le_iff₀ (drop_pos ht n j)).mpr ih
    have hc := pow_le_pow_left₀ (div_pos (drop_pos hs n j) (drop_pos ht n j)).le hd (j+2)
    rw [← pow_mul,mul_comm (j+1) (j+2),pow_mul] at hc
    rw [← div_le_iff₀ (drop_pos ht n (j+1))]
    by_contra! he
    exact (pow_lt_pow_left₀ he (by positivity) (Nat.succ_ne_zero j)).not_ge (h.trans hc)

theorem separated (ha : α ∈ Ioo (0:ℝ) (1/2)) (he : densityE α = 0)
    (ht : 0 < t) (hst : t < parameter α) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      (∃ j, 1 ≤ j ∧ j < k ∧ dropAt (parameter α) n j < b^(j+1)*dropAt t n j) ∧
      ∀ m, ∃ j ≥ m, b^(j+1)*dropAt t n j < dropAt (parameter α) n j := by
  obtain ⟨b,hb,hb',k,hk⟩ := early ht hst
  exact ⟨b,hb,hb',k,hk.and (late ha he ht.le hb hb')⟩

theorem rebound (ha : α ∈ Ioo (0:ℝ) (1/2)) (he : densityE α = 0)
    (ht : 0 < t) (hst : t < parameter α) :
    ∀ᶠ n : ℕ in atTop, ∃ j ≥ 1, rises (parameter α) t n j := by
  obtain ⟨b,hb,_,k,hk⟩ := separated ha he ht hst
  filter_upwards [hk] with n hn
  obtain ⟨i,hi,_,hd⟩ := hn.1
  obtain ⟨j,hj,hj'⟩ := hn.2 i
  by_contra! hx
  exact hj'.not_ge (propagate (parameter_pos ha) ht hb hd.le
    (fun l hl => hx l (hi.trans hl)) j hj)

theorem positive_of_order (ha : α ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) (hst : t < parameter α)
    (h : ∀ m : ℕ, ∃ n ≥ m, ∀ j ≥ 1, ¬rises (parameter α) t n j) :
    0 < densityE α := by
  by_contra! hd
  have he := le_antisymm hd (density_nonneg (Ioo_subset_Icc_self ha))
  obtain ⟨m,hm⟩ := eventually_atTop.mp (rebound ha he ht hst)
  obtain ⟨n,hn,hx⟩ := h m
  obtain ⟨j,hj,hj'⟩ := hm n hn
  exact hx j hj hj'

end
end Theory.KitaevPauli.Ring.Rebound
