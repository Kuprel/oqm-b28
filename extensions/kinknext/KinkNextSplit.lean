import KinkWindowBudget

/-! Include all contributions at separation two. Separate the remaining signed sum. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Theory.KitaevCut.KinkNext
open Kink Matrix Finset Filter Set Join KitaevLimit Theory.KitaevCut.Localization ReflectCut
open scoped Topology
noncomputable section

variable {n i j m : ℕ} {t a r s p : ℝ} {v w u : V n}
open KinkWindow

noncomputable def cost : ∀ n, V n → ℝ
  | 0, v => pin v v
  | 1, v => pin v v
  | 2, v => pin v v
  | n+3, v => 2 * cost (n+2) (avg (n+2) v)

noncomputable def second : ∀ n, V n → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, v => pin (high v) (high v)
  | n+3, v => 2 * second (n+2) (avg (n+2) v)

noncomputable def later : ∀ n, V n → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, _ => 0
  | n+3, v => 2 * later (n+2) (avg (n+2) v) + pin (high v) (high v)

def short (x : V n) := (x (vac n))^2 + blocks cost n x

theorem short_step (x : V (n+1)) : short x = short (lo x) + cost n (hi x) := by
  rw [short,blocks,short,vac,add_assoc]
  rfl

theorem cost_step (x : V (n+3)) : cost (n+3) x = 2 * cost (n+2) (avg (n+2) x) := by
  rw [cost]

theorem cost_eq (v : V n) : cost n v = fee v + second n v := by
  induction n with
  | zero => rw [cost,pin_budget,fee,distant,second]
  | succ n ih =>
    cases n with
    | zero => rw [cost,pin_budget,fee,distant,second]
    | succ n =>
      cases n with
      | zero =>
        rw [cost,pin_budget,fee,distant,distant,second]
        ring
      | succ n =>
        rw [cost,second,fee_step,ih]
        ring

theorem split_price (v : V n) : pin v v = cost n v + later n v := by
  induction n with
  | zero => rw [cost,later,add_zero]
  | succ n ih =>
    cases n with
    | zero => rw [cost,later,add_zero]
    | succ n =>
      cases n with
      | zero => rw [cost,later,add_zero]
      | succ n => rw [cost,later,pin_split,ih];ring

theorem short_eq (x : V n) :
    short x = core x - 3 * blocks adjacent n x + blocks second n x := by
  induction n with
  | zero => rw [short,core,blocks,blocks,blocks,blocks];ring
  | succ n ih =>
    change short x = near x + blocks second (n+1) x
    rw [short_step,near_step,blocks,ih,cost_eq]
    change near (lo x) + blocks second n (lo x) + (fee (hi x) + second n (hi x)) =
      near (lo x) + fee (hi x) + (blocks second n (lo x) + second n (hi x))
    ring

theorem base_eq (x : V n) : base x x = short x + blocks later n x := by
  induction n with
  | zero => rw [short,base_zero,vac,blocks,blocks];ring
  | succ n ih =>
    rw [short_step,base_more,blocks,ih,split_price]
    change short (lo x) + blocks later n (lo x) + (cost n (hi x) + later n (hi x)) =
      short (lo x) + cost n (hi x) + (blocks later n (lo x) + later n (hi x))
    ring

theorem slope_eq (ht : 0 < t) (hu : Good (D t n) u 0) :
    t * (u ⬝ᵥ (direction n *ᵥ u)) = short u + blocks later n u := by
  rw [← base_eq,Kink.root ht hu,← Kink.split]

end
end Theory.KitaevCut.KinkNext
