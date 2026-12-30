import RenewalLift

/-!
# Summation over all choices of the middle word

The sum at depth n covers words of length strictly below n. Both ends
can be summed first. Removing a common first or last bit telescopes
against the next level, leaving only the empty middle.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
noncomputable section

def nodes : ℕ → Series → ℝ
  | 0, _ => 0
  | n+1, f => f [] + nodes n (fun w => f (false :: w)) + nodes n (fun w => f (true :: w))

def front (f : Series) : Series := fun w =>
  f w - f (false :: w) - f (true :: w)
def back (f : Series) : Series := fun w =>
  f w - f (w ++ [false]) - f (w ++ [true])

def Stops (n : ℕ) (f : Series) : Prop := ∀ w, n ≤ w.length → f w = 0

variable {n : ℕ} {f : Series}

theorem nodes_last (d : ℕ) (u : Series) :
    nodes (d+1) u = u [] + nodes d (fun w => u (w ++ [false])) +
      nodes d (fun w => u (w ++ [true])) := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    rw [nodes, ih (fun w => u (false :: w)), ih (fun w => u (true :: w))]
    simp only [nodes, List.nil_append, List.cons_append]
    ring

theorem nodes_nn (hf : ∀ w, 0 ≤ f w) (d : ℕ) : 0 ≤ nodes d f := by
  induction d generalizing f with
  | zero => exact le_refl _
  | succ d ih =>
    rw [nodes]
    exact add_nonneg (add_nonneg (hf _) (ih fun _ => hf _)) (ih fun _ => hf _)

theorem nodes_add (d : ℕ) (u v : Series) :
    nodes d (u + v) = nodes d u + nodes d v := by
  induction d generalizing u v with
  | zero => simp [nodes]
  | succ d ih =>
    rw [nodes, nodes, nodes]
    have h (i : Bool) :
        nodes d (fun w => (u + v) (i :: w)) =
          nodes d (fun w => u (i :: w)) + nodes d (fun w => v (i :: w)) :=
      ih (fun w => u (i :: w)) (fun w => v (i :: w))
    rw [h,h,Pi.add_apply]
    ring

theorem nodes_sub (d : ℕ) (u v : Series) :
    nodes d (u - v) = nodes d u - nodes d v := by
  have h := nodes_add d (u-v) v
  rw [sub_add_cancel] at h
  linarith

theorem nodes_smul (d : ℕ) (c : ℝ) (u : Series) :
    nodes d (c • u) = c * nodes d u := by
  induction d generalizing u with
  | zero => simp [nodes]
  | succ d ih =>
    rw [nodes,nodes]
    have h (i : Bool) : nodes d (fun w => (c • u) (i :: w)) =
        c * nodes d (fun w => u (i :: w)) := ih (fun w => u (i :: w))
    rw [h,h,Pi.smul_apply,smul_eq_mul]
    ring

theorem Stops.fixed (hf : Stops n f) : nodes (n+1) f = nodes n f := by
  induction n generalizing f with
  | zero => simp [nodes,hf [] (by simp)]
  | succ n ih =>
    have h (i : Bool) : Stops n (fun w => f (i :: w)) := by
      intro w hw
      exact hf _ (by simpa using hw)
    rw [nodes, ih (h false), ih (h true), nodes]

theorem Stops.left (hf : Stops n f) : nodes n (front f) = f [] := by
  change nodes n (f - (fun w => f (false :: w)) - (fun w => f (true :: w))) = _
  rw [nodes_sub,nodes_sub]
  have he := hf.fixed
  rw [nodes] at he
  linarith

theorem Stops.right (hf : Stops n f) : nodes n (back f) = f [] := by
  change nodes n (f - (fun w => f (w ++ [false])) - (fun w => f (w ++ [true]))) = _
  rw [nodes_sub,nodes_sub]
  have he := hf.fixed
  rw [nodes_last] at he
  linarith

theorem Stops.rest (hf : Stops n f) : Stops n (back f) := by
  intro w hw
  rw [back,hf w hw,hf _ (by simp; omega),hf _ (by simp; omega)]
  ring

theorem telescope {a b c d : Series}
    (hb : Stops n b) (hc : Stops n c) (hd : Stops n d)
    (h : ∀ w, 0 ≤ a w - front b w - back c w + front (back d) w) :
    b [] + c [] - d [] + d [false] + d [true] ≤ nodes n a := by
  have hh : 0 ≤ nodes n (a - front b - back c + front (back d)) :=
    nodes_nn h n
  rw [nodes_add,nodes_sub,nodes_sub,hb.left,hc.right,hd.rest.left] at hh
  simp only [back,List.nil_append] at hh
  linarith

end
end Theory.KitaevCut.Renewal.Ends
