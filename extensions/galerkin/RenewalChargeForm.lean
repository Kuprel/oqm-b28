import RenewalMoment

/-!
# The charge on each length

The virtual bit only changes the coefficient on the first flip.
Symmetry cancels the cross terms at the next length except for the
single flip at the adjoining position.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Galerkin
open Finset
noncomputable section

def dotAt (n : ℕ) (u v : Series) := ∑ w, layer n u w * layer n v w
def flipCharge (e t : ℝ) (u : Series) := charge e u + t • toggle u

variable (e t s : ℝ) (n : ℕ) (u v z : Series)

theorem dot_self : dotAt n u u = mass n u := by simp [dotAt, mass, pow_two]

theorem dot_symm : dotAt n u v = dotAt n v u := by
  exact sum_congr rfl (fun w _ => mul_comm _ _)

theorem dot_succ : dotAt (n+1) u v =
    dotAt n (tailAt false u) (tailAt false v) + dotAt n (tailAt true u) (tailAt true v) := by
  unfold dotAt
  change (∑ w : Cube n ⊕ Cube n, layer (n+1) u w * layer (n+1) v w) = _
  rw [Fintype.sum_sum_type]
  rfl

theorem dot_parts : dotAt n (s • u + t • v) z = s*dotAt n u z + t*dotAt n v z := by
  simp [dotAt, layer, Finset.mul_sum, ← sum_add_distrib, _root_.add_mul, mul_assoc]

theorem dot_mass : mass n (s • u + t • v) =
    s^2*mass n u + t^2*mass n v + 2*s*t*dotAt n u v := by
  rw [← dot_self, dot_parts, dot_symm n u, dot_symm n v, dot_parts, dot_parts,
    dot_self, dot_self, dot_symm n v u]
  ring

theorem toggle_symm : dotAt n (toggle u) v = dotAt n u (toggle v) := by
  cases n with
  | zero => simp [dotAt, layer, word]
  | succ n => rw [dot_succ,dot_succ,tailAt_toggle0,tailAt_toggle1,tailAt_toggle0,
      tailAt_toggle1, add_comm]

theorem dot_toggle : -(mass n u + mass n v) ≤ 2*dotAt n u (toggle v) := by
  have ht : mass n (toggle v) ≤ mass n v := by
    cases n with
    | zero => simp [mass_zero, sq_nonneg]
    | succ k => rw [mass_succ,mass_succ,tailAt_toggle0,tailAt_toggle1,add_comm]
  have h := mass_nonneg n ((1:ℝ) • u + (1:ℝ) • toggle v)
  rw [dot_mass] at h
  linarith

theorem flip_zero : flipCharge e t u [] = 0 := by simp [flipCharge]

theorem flip_head : tailAt false (flipCharge e t u) =
    (e+t) • tailAt true u + (1:ℝ) • flipCharge e 0 (tailAt false u) := by
  funext w
  simp [flipCharge, tailAt, charge, toggle]
  ring

theorem flip_tail : tailAt true (flipCharge e t u) =
    (e+t) • tailAt false u + (-1:ℝ) • flipCharge e 2 (tailAt true u) := by
  funext w
  simp [flipCharge, tailAt, charge, toggle]
  ring

theorem flip_symm : dotAt n (flipCharge e t u) v = dotAt n u (flipCharge e t v) := by
  induction n generalizing u v t with
  | zero => simp [dotAt, layer, word, flip_zero]
  | succ n ih =>
    rw [dot_succ, dot_succ, flip_head, flip_head, flip_tail, flip_tail,
      dot_symm n (tailAt false u), dot_symm n (tailAt true u),
      dot_parts, dot_parts, dot_parts, dot_parts, ih 0, ih 2, dot_symm n (tailAt true v) (tailAt false u),
      dot_symm n (tailAt false v) (tailAt true u),
      dot_symm n (flipCharge e 0 (tailAt false v)), dot_symm n (flipCharge e 2 (tailAt true v))]
    ring

theorem flip_adjacent :
    dotAt n v (flipCharge e 0 u) - dotAt n u (flipCharge e 2 v) =
      -2*dotAt n u (toggle v) := by
  rw [dot_symm n v, flip_symm]
  have h : flipCharge e 2 v = (1:ℝ) • flipCharge e 0 v + (2:ℝ) • toggle v := by
    simp [flipCharge]
  rw [h, dot_symm n u ((1:ℝ) • _ + _), dot_parts, dot_symm n _ u, dot_symm n (toggle v) u]
  ring

theorem flip_mass : mass (n+1) (flipCharge e t u) =
    mass n (flipCharge e 0 (tailAt false u)) + mass n (flipCharge e 2 (tailAt true u)) +
    (e+t)^2*mass (n+1) u - 4*(e+t)*dotAt n (tailAt false u) (toggle (tailAt true u)) := by
  rw [mass_succ, flip_head, flip_tail, dot_mass, dot_mass, mass_succ]
  linarith [congrArg (fun b => 2*(e+t)*b)
    (flip_adjacent e n (tailAt false u) (tailAt true u))]

end
end Theory.KitaevCut.Renewal.Galerkin
