import OccupMargin

/-!
# The suffix after a marked occupied bit
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Occup
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

/-- Take any prefix ending at the (j+1)-st occupied bit, retaining the full
vector on the remaining m bits. Neither the bit positions nor their spacing
are prescribed. -/
def After (m : ℕ) (v : Cube m → ℝ) : ∀ n, (Cube n → ℝ) → ℕ → Prop :=
  Nat.rec (motive := fun n => (Cube n → ℝ) → ℕ → Prop) (fun _ _ => False)
    (fun _ F u j => F (kept u) j ∨ Nat.casesOn (motive := fun _ => Prop) j
      ((Sigma.mk (β := fun i => Cube i → ℝ) m v) = ⟨_,added u⟩) (F (added u)))

theorem after_nil (v : Cube m → ℝ) (u : Cube 0 → ℝ) (j : ℕ) :
    ¬ After m v 0 u j := id

theorem after_head (v : Cube m → ℝ) (u : Cube (n+1) → ℝ) :
    After m v (n+1) u 0 ↔ After m v n (kept u) 0 ∨ (Sigma.mk (β := fun i => Cube i → ℝ) m v) = ⟨n,added u⟩ := Iff.rfl

theorem after_step (v : Cube m → ℝ) (u : Cube (n+1) → ℝ) (j : ℕ) :
    After m v (n+1) u (j+1) ↔
      After m v n (kept u) (j+1) ∨ After m v n (added u) j := Iff.rfl

/-- Twice the cost of flipping immediately after the first occupied bit,
less twice the first-bit cost, with the empty and singleton masses added. -/
def balance (v : Cube m → ℝ) :=
  sector m v 0 + sector m v 1 + 2*(charge m v 0 - gap v)

theorem margin_head (u : Cube (n+1) → ℝ) :
    margin u 0 = margin (kept u) 0 + balance (added u) := by
  unfold margin balance
  rw [sector_step,sector_step,charge_head,charge_step]
  ring

theorem margin_step (u : Cube (n+1) → ℝ) (j : ℕ) :
    margin u (j+1) = margin (kept u) (j+1) + margin (added u) j := by
  unfold margin
  rw [sector_step,sector_step,charge_step,charge_step]
  ring

theorem negative_after {u : Cube n → ℝ} (h : margin u j < 0) :
    ∃ m, m+j < n ∧ ∃ v, After m v n u j ∧ balance v < 0 := by
  induction n generalizing j with
  | zero =>
    simp [margin,sector_empty,charge_nil] at h
  | succ n ih =>
    cases j with
    | zero =>
      rw [margin_head] at h
      by_cases a : margin (kept u) 0 < 0
      · obtain ⟨m,hm,v,hv,hw⟩ := ih a
        exact ⟨m,by omega,v,(after_head _ _).mpr (.inl hv),hw⟩
      exact ⟨n,by omega,added u,(after_head _ _).mpr (.inr rfl),by linarith⟩
    | succ j =>
      rw [margin_step] at h
      by_cases a : margin (kept u) (j+1) < 0
      · obtain ⟨m,hm,v,hv,hw⟩ := ih a
        exact ⟨m,by omega,v,(after_step _ _ _).mpr (.inl hv),hw⟩
      obtain ⟨m,hm,v,hv,hw⟩ := ih (show margin (added u) j < 0 by linarith)
      exact ⟨m,by omega,v,(after_step _ _ _).mpr (.inr hv),hw⟩

end
end Theory.KitaevCut.Occup
