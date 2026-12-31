import InsetHubTest

/-!
# Error estimates for short products and rounded products
-/
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Metal Matrix Board Minor
open Guard (Rows)
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {p : Frame I} {q : Frame J} {r : Frame K}
    {A B C : Rows} {X : Matrix I J ℝ} {Y : Matrix J K ℝ} {Z : Matrix I K ℝ}
    {a b x y : ℝ}

theorem Near.raw_box (h : Near p q (slab q.n A) Iron.scale X a) :
    Box ((slab q.n A).mat p q Iron.scale) (2^24) := by
  simpa only [cap_value] using h.grid

theorem short_cap {m : ℕ} (hm : m ≤ 512) :
    4*(m*radius*radius + Iron.scale*radius) ≤ radix :=
  le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)) _)) (by decide)

theorem Near.round_prod (h : Near p q (slab q.n A) Iron.scale X a)
    (g : Near q r (slab r.n B) Iron.scale Y b) (hn : q.n ≤ 512)
    (hs : Box ((slab q.n A).mat p q Iron.scale) x)
    (ht : Box ((slab r.n B).mat q r Iron.scale) y)
    (hc : ∀ i < p.n, roundProduct q.n r.n A B C i = true) :
    Near p r (slab r.n C) Iron.scale (X*Y) (error q.n a b x y + residue) := by
  simp only [roundProduct,act_eq,Bool.and_eq_true] at hc
  exact (h.times_small g hs ht).trim (clipped_fit (fun i hi => (hc i hi).1))
    (short_cap hn) fun i hi => (hc i hi).2

theorem Near.round_trans (h : Near p q (slab q.n A) Iron.scale X a)
    (g : Near p r (slab r.n B) Iron.scale Z b) (hn : p.n ≤ 512)
    (hs : Box ((slab q.n A).mat p q Iron.scale) x)
    (ht : Box ((slab r.n B).mat p r Iron.scale) y)
    (hc : ∀ i < q.n, roundTrans p.n q.n r.n A B C i = true) :
    Near q r (slab r.n C) Iron.scale (Xᵀ*Z) (error p.n a b x y + residue) := by
  simp only [roundTrans,loss_eq,Bool.and_eq_true] at hc
  exact (h.t_times_small g hs ht).trim (clipped_fit (fun i hi => (hc i hi).1))
    (short_cap hn) fun i hi => (hc i hi).2

/-- The weight is exact. Using a checked column sum avoids multiplying
the largest entry by the dimension in the error of this product. -/
theorem Near.round_weight (h : Near p q (slab q.n A) Iron.scale X (1/2^167))
    (g : Near p r (slab r.n B) Iron.scale Z 0) (hn : p.n ≤ 512)
    (hz : ∀ j, (∑ i, |Z i j|) ≤ (128:ℝ))
    (hc : ∀ i < q.n, roundTrans p.n q.n r.n A B C i = true) :
    Near q r (slab r.n C) Iron.scale (Xᵀ*Z) (1/2^159) := by
  simp only [roundTrans,loss_eq,Bool.and_eq_true] at hc
  have eq : (slab r.n B).mat p r Iron.scale = Z := by
    ext i j
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp (g.close i j))).symm
  have he : Near q r (Board.tProd p.n (slab q.n A) (slab r.n B))
      (Iron.scale*Iron.scale) (Xᵀ*Z) (1/2^167 * 128) := by
    refine ⟨h.fits.t_times g.fits,Nat.mul_pos h.scale g.scale,?_⟩
    rw [Board.t_product,eq,← Matrix.sub_mul,← transpose_sub]
    intro i j
    rw [Matrix.mul_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ k, (1/2^167:ℝ) * |Z k j| := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul,transpose_apply]
        exact mul_le_mul_of_nonneg_right (h.close k i) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hz j) (by positivity)
  apply (he.trim (clipped_fit (fun i hi => (hc i hi).1)) (short_cap hn)
    (fun i hi => (hc i hi).2)).widen
  norm_num [residue]


theorem cap_four (h : ∀ i < p.n, clipped q.n (2^226) A i = true) :
    Box ((slab q.n A).mat p q Iron.scale) 4 := by
  exact (clipped_box (p := p) (q := q) h (by decide) (by decide)).weaken
    (by norm_num [scale])

theorem error_order {m n : ℕ} (hn : m ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : error m a b x y ≤ error n a b x y := by
  unfold error
  gcongr

theorem Near.short_prod (h : Near p q (slab q.n A) Iron.scale X (1/2^158))
    (g : Near q r (slab r.n B) Iron.scale Y (1/2^223)) (hn : q.n ≤ 40)
    (ht : Box ((slab r.n B).mat q r Iron.scale) 4)
    (hc : ∀ i < p.n, roundProduct q.n r.n A B C i = true) :
    Near p r (slab r.n C) Iron.scale (X*Y) (1/2^150) := by
  apply (h.round_prod g (hn.trans (by decide)) h.raw_box ht hc).widen
  exact (add_le_add_left (error_order hn (by positivity) (by positivity)
    (by positivity) (by positivity)) _).trans (by norm_num [error,residue])

end
end Theory.KitaevCut.Inset.Machine.Iron
