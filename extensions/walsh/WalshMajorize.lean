import WalshShift

/-!
# Uniform bounds for mixed overlaps under bit flips
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Walsh
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

theorem vacuum_plus (x y : Vec n) (a : Cube n) (h : ∀ i, 0 ≤ (flat x + twist y) i) :
    |y a| ≤ x a := by
  induction n with
  | zero =>
    have ha := h (Sum.inl a)
    have hb := h (Sum.inr a)
    rw [twist_z] at ha hb
    change 0 ≤ x a + y a at ha
    change 0 ≤ x a + -y a at hb
    apply abs_le.mpr; constructor <;> linarith
  | succ n ih =>
    cases a with
    | inl i =>
      apply ih (x := kept x) (y := kept y) i
      intro j
      have hh : 0 ≤ kept (flat x + twist y) j := h (Sum.inl j)
      rwa [keep_add,keep_twist,keep_flat] at hh
    | inr i =>
      have hneg : |((-1:ℝ) • added y) i| = |y (Sum.inr i)| := by
        rw [neg_one_smul,Pi.neg_apply,abs_neg];rfl
      rw [← hneg]
      apply ih (x := added x) (y := (-1:ℝ) • added y) i
      intro j
      rw [twist_scale,neg_one_smul]
      have hh : 0 ≤ added (flat x + twist y) j := h (Sum.inr j)
      rwa [add_add,add_twist,add_flat] at hh

variable {u x y : Vec n} {v : Vec (n+1)}

def Below (x y : Vec n) : Prop := ∀ i, |walsh x i| ≤ walsh y i

theorem Below.shift (h : Below x y) (i : ℕ) : Below (x ∘ FarSign.flip n i) y :=
  fun j => (abs_flip i x j).trans_le (h j)

theorem Below.head (h : Below x y) : Below (T n *ᵥ x) y := by
  have e : T n *ᵥ x = x ∘ FarSign.flip n 0 := by
    cases n with
    | zero => rw [zero_T]; rfl
    | succ n => apply halves_eq <;> simp only [keep_T,add_T] <;> rfl
  rw [e]
  exact h.shift 0

theorem Below.main (h : Below x y) (ht : 0 < t) (hu : Good (D t n) u s) :
    x ⬝ᵥ u ≤ y ⬝ᵥ u := by
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^n by positivity)
  rw [← walsh_dot,← walsh_dot]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (h i)) (ground_pos ht hu i).le

theorem kept_below (hr : 0 < r) (hv : Good (D r (n+1)) v s) : Below (kept v) (kept v) :=
  fun j => (abs_of_pos (kept_pos hr hv j)).le

theorem added_below (hr : 0 < r) (hv : Good (D r (n+1)) v s) : Below (added v) (kept v) := by
  have h := ground_pos hr hv
  rw [walsh_next] at h
  exact fun j => vacuum_plus _ _ j (fun i => (h i).le)

theorem signed_bound (ht : 0 < t) (hu : Good (D t n) u s)
    (hx : ∀ j, 0 ≤ x j) (h : Below x y) (i : ℕ) :
    |FarSign.act n i x ⬝ᵥ u| ≤ u ⬝ᵥ y := by
  rw [dotProduct_comm u y]
  refine le_trans ?_ ((h.shift i).main ht hu)
  unfold dotProduct
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
  simp only [FarSign.act,abs_mul,FarSign.sign_abs,one_mul,abs_of_nonneg (hx _),
    abs_of_nonneg (hu.nonneg _),Function.comp_apply]
  exact le_rfl

end
end Theory.KitaevCut.Walsh
