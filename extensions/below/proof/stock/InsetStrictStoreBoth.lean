import InsetStrictStoreSums

/-!
# The second multiplication and the two single-state delays
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace Theory.KitaevCut.Inset.Machine.StrictStorage
open Finset Guard

variable {d : Source} {n : ℕ} {c : Table}

theorem middle_eq (h : Valid d n c) (y : ℕ) :
    middle n c y = weigh n (fun i => component d n y (.C i)) := by
  rw [middle,total_eq,sum_add_distrib,
    weave n n (fun k => get y (2*n+k)) (R d) (fun k => short n (c.R k))
      (fun _ hk => (h.columns hk).2.2.1.expand),
    weave n n (fun k => get y (3*n+2+k)) (H d) (fun k => short n (c.H k))
      (fun _ hk => (h.columns hk).2.2.2.1.expand),
    h.tails.1.expand,h.tails.2.1.expand,weigh_mul,weigh_mul,weigh_add,weigh_add,weigh_add]
  apply congrArg (weigh n)
  funext i
  rw [component,parts n (fun k p => get y k * entry d (.C i) p)]
  simp [entry]
  abel

theorem delays_eq (d : Source) (n y : ℕ) :
    pair d n y = component d n y .Y ∧ pair d n y = component d n y .X := by
  rw [pair,total_eq]
  constructor
  · rw [component,parts n (fun k p => get y k * entry d .Y p)]
    simp [entry]
  · rw [component,parts n (fun k p => get y k * entry d .X p)]
    simp [entry]

theorem both_eq (h : Valid d n c) (y : ℕ) :
    both d n c y = weigh (4*n+2) (fun i => component d n y (addr n i)) := by
  rw [weigh_parts n (component d n y),← low_eq h,← (high_eq h y).1,
    ← (high_eq h y).2,← middle_eq h,← (delays_eq d n y).1,← (delays_eq d n y).2,both]
  ring

end Theory.KitaevCut.Inset.Machine.StrictStorage
