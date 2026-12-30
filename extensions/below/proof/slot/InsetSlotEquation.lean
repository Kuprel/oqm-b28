import InsetSlotEdge

/-!
# The rows that vanish on every visible triple
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Theory.KitaevCut.Inset.Machine.Iron.Slot
open Shell Ends.Line Matrix Finset
noncomputable section
variable {a b : Side} {c : Center} {i j : ℕ}

theorem equation_ok (hl : a.vacuum < 26) (hr : b.vacuum < 38) (r : ℕ) :
    (equation a b r).valid 2964 := by
  unfold equation
  split
  · exact tick_ok _ _ (by decide) hl hr
  · dsimp only
    split
    · exact edge_ok hl (by omega) (fun _ hk _ ht => tick_ok _ _ hk ht (by omega))
    · exact edge_ok hr (by omega) (fun _ hk _ ht => tick_ok _ _ hk (by omega) ht)

theorem permits.left_end (h : permits a b c) (ha : 0 < a.unit)
    (hl : a.vacuum < 26) (hi : i < 26) (hj : j < 38) :
    (edge a 26 i (fun d k => tick a b d k j)).run 2964 (sample c) = 0 :=
  run_edge (x := c.x) (y := c.z false) (z := c.z true)
    (Z := fun d k => tick a b d k j) ha hl hi ⟨j,hj⟩ _
    (fun k => h.tick_eq (by decide : 0 < 3) k.isLt hj)
    (fun k => h.tick_eq (by decide : 1 < 3) k.isLt hj)
    (fun k => h.tick_eq (by decide : 2 < 3) k.isLt hj) h.before

theorem permits.right_end (h : permits a b c) (hb : 0 < b.unit)
    (hr : b.vacuum < 38) (hi : i < 26) (hj : j < 38) :
    (edge b 38 j (fun d k => tick a b d i k)).run 2964 (sample c) = 0 :=
  run_edge (x := c.xᵀ) (y := (c.z false)ᵀ) (z := (c.z true)ᵀ)
    (Z := fun d k => tick a b d i k) hb hr hj ⟨i,hi⟩ _
    (fun k => h.tick_eq (by decide : 0 < 3) hi k.isLt)
    (fun k => h.tick_eq (by decide : 1 < 3) hi k.isLt)
    (fun k => h.tick_eq (by decide : 2 < 3) hi k.isLt) h.after

theorem permits.equation_zero (h : permits a b c)
    (hl : a.vacuum < 26) (hr : b.vacuum < 38)
    (ha : 0 < a.unit) (hb : 0 < b.unit) (r : ℕ) :
    (equation a b r).run 2964 (sample c) = 0 := by
  unfold equation
  split
  · rw [h.tick_eq (by decide : 0 < 3) hl hr]
    exact vac_at hl hr h
  · dsimp only
    split
    · exact h.left_end ha hl (by omega) (by omega)
    · exact h.right_end hb hr (by omega) (by omega)

theorem combine_ok {n : ℕ} (z : ℕ) {f : ℕ → Form} (h : ∀ k, (f k).valid n) :
    (combine z f).valid n := Form.total_ok (fun _ _ => (h _).by_int _)

theorem combine_eval (z : ℕ) (f : ℕ → Form) (n : ℕ) (x : ℕ → ℝ) :
    (combine z f).run n x =
      ∑ k ∈ range (arity z), (amount z k:ℝ) * (f (pointer z k)).run n x := by
  simp only [combine,Form.run_total,Form.run_mul]

end
end Theory.KitaevCut.Inset.Machine.Iron.Slot
