import InsetJointTelescope

/-!
# Telescoping in two independent directions
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Inset.Joint
open Finset Separator Lengths
noncomputable section

variable {s t e C a b : ℝ} {f g : Series} {K : Field} {m N : ℕ}

theorem paired_sum (s t : ℝ) (f g : Series) (C : ℝ) (m : ℕ) :
    ∑ u ∈ short m, ∑ v ∈ short m, C * (point s f u * point t g v) =
    C * (∑ u ∈ short m, point s f u) * (∑ v ∈ short m, point t g v) := by
  rw [mul_assoc,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun u _ => by rw [Finset.mul_sum,Finset.mul_sum]

theorem Storage.rectangle (h : Storage K e C) (hc : 0 ≤ C)
    (hs : s ∈ Radius) (ht : t ∈ Radius) (hf : AtMost s a f) (hg : AtMost t b g)
    (fp : FiniteAt f N) (gp : FiniteAt g N) (hm : N < m) :
    ∑ u ∈ short m, ∑ v ∈ short m, loss e s t f g u v ≤ C*a^2*b^2 := by
  have d := hf.weighted.decay (by linarith [hs.1] : 1 < s)
  have d' := hg.weighted.decay (by linarith [ht.1] : 1 < t)
  let A := firstValue K s t f g
  have h0 : ∑ u ∈ short m, ∑ v ∈ short m, (A (false::u) v - A u v) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun v _ => h.clearLeft fp hm s t g v
  apply (sum_le_sum fun u _ => sum_le_sum fun v _ => h.step hs ht d d' u v).trans
  simp only [sum_add_distrib,h.clearRight gp hm s t f,add_zero]
  rw [h0,add_zero,paired_sum]
  have h1 := hf.words (short m)
  have h2 := hg.words (short m)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) h2
    (sum_nonneg fun _ _ => point_nonneg ..) (mul_nonneg hc (sq_nonneg _))

def revLeft (p : Pair) : Pair := (p.1.reverse,p.2)

theorem revLeft_inj : Function.Injective revLeft := by
  intro p q h
  simpa [revLeft] using congrArg revLeft h

theorem Storage.finite (h : Storage K e C) (hc : 0 ≤ C)
    (hs : s ∈ Radius) (ht : t ∈ Radius) (hf : AtMost s a f) (hg : AtMost t b g)
    (fp : FiniteAt f N) (gp : FiniteAt g N) (S : Finset Pair) :
    ∑ p ∈ S, cost e s t f g p ≤ C*a^2*b^2 := by
  let m := S.sup (fun p => p.1.length + p.2.length) + N + 1
  have hm : N < m := by unfold m; omega
  have hf' : FiniteAt (reflected f) N :=
    fun w hw => fp w.reverse (by rwa [List.length_reverse])
  let F (p : Pair) := loss e s t (reflected f) g p.1 p.2
  have h0 : ∑ p ∈ S, cost e s t f g p = ∑ p ∈ S.image revLeft, F p := by
    rw [sum_image revLeft_inj.injOn]
    simp only [F,loss,reflected_twice,revLeft,List.reverse_reverse]
  have hi : S.image revLeft ⊆ short m ×ˢ short m := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have hq' := le_sup (f := fun p : Pair => p.1.length + p.2.length) hq
    simp only [mem_product,short,mem_levels,mem_range,revLeft,List.length_reverse,m]
    omega
  rw [h0]
  apply (sum_le_sum_of_subset_of_nonneg (f := F) hi (fun _ _ _ => nonneg ..)).trans
  rw [sum_product]
  exact h.rectangle hc hs ht hf.reflected hg hf' gp hm

end
end Theory.KitaevCut.Inset.Joint
