import InsetRelayRead

/-!
# The residual budget

In each branch the rounding of A X is tested before multiplication
on the right. The final test checks the sum of both products.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal.Relay
open Ends Ends.Line Matrix Board Minor
noncomputable section

def firstError (p : ℕ) (e : ℝ) :=
  error p e 0 4 4096 + ((2^234:ℕ):ℝ)/((scale:ℝ)*scale)

def eachError (p q : ℕ) (e : ℝ) :=
  error q (firstError p e) (1/2^218) 4096 4

def maxError (p q : ℕ) (e : ℝ) :=
  1/2^202 + (eachError p q e + eachError p q e +
    ((2^240:ℕ):ℝ)/((scale:ℝ)*scale))

theorem max_mono {p q r s : ℕ} {e : ℝ}
    (hp : p ≤ r) (hq : q ≤ s) (he : 0 ≤ e) : maxError p q e ≤ maxError r s e := by
  unfold maxError eachError firstError error
  gcongr

theorem budget {p q : ℕ} (hp : p ≤ 128) (hq : q ≤ 128) :
    maxError p q (1/2^218) ≤ 1/2^188 :=
  (max_mono hp hq (by positivity)).trans
    (by norm_num [maxError,eachError,firstError,error,scale])

theorem budget_low {p q : ℕ} (hp : p ≤ 40) (hq : q ≤ 128) :
    maxError p q (1/2^223) ≤ 1/2^194 :=
  (max_mono hp hq (by positivity)).trans
    (by norm_num [maxError,eachError,firstError,error,scale])

variable {I J N : Type} [Fintype I] [Fintype J] [Fintype N]
    {p : Frame I} {q : Frame J} {s : Frame N} {c : Relay}
    {A : Bool → Matrix I I ℝ} {B : Bool → Matrix J J ℝ} {e : ℝ}

structure Source (c : Relay) (p : Frame I) (q : Frame J) (A : Bool → Matrix I I ℝ)
    (B : Bool → Matrix J J ℝ) (e : ℝ) : Prop where
  rows : p.n ≤ 128
  cols : q.n ≤ 128
  live : 0 < q.n
  left : ∀ d, Near p p (slab p.n (c.A d)) scale (A d) e
  right : ∀ d, Near q q (slab q.n (c.B d)) scale (B d) (1/2^218)

theorem Checked.intermediate (g : c.Checked p.n q.n s.n)
    (h : c.Source p q A B e) (d : Bool) :
    Near (p.times q) s (slab s.n (c.Y d)) scale
      (bundle fun t => A d * c.value p q s t) (firstError p.n e) := by
  have hv : ∀ i < p.n*q.n, c.multiply p.n q.n s.n d i = true := by
    cases d
    · exact g.zero
    · exact g.one
  simp only [multiply,advance_eq] at hv
  exact ((h.left d).left_small g.exact h.live (g.smallA d) g.smallX).snap_to
    (clipped_fit (g.y d)) scale_pos scale_pos (by decide : 0 < 2^234) (by decide)
    (room (h.rows.trans (by decide))) hv

theorem Checked.product (g : c.Checked p.n q.n s.n)
    (h : c.Source p q A B e) (d : Bool) :
    Near (p.times q) s (spin q.n q.n s.n (c.B d) (c.Y d)) (scale*scale)
      (bundle fun t => A d * c.value p q s t * (B d)ᵀ) (eachError p.n q.n e) := by
  rw [spin_eq]
  exact (h.right d).right_small (g.intermediate h d) h.live (g.smallB d) (g.smallY d)

theorem space {n : ℕ} (hn : n ≤ 128) :
    4 * (n*radius*radius+n*radius*radius+scale*(radius+radius)) ≤ radix := by
  apply le_trans (b := 4*(128*radius*radius+128*radius*radius+scale*(radius+radius)))
  · gcongr
  · decide

theorem Checked.discrepancy (g : c.Checked p.n q.n s.n) (h : c.Source p q A B e)
    {F : N → Matrix I J ℝ}
    (hf : Near (p.times q) s (slab s.n c.F) scale (bundle F) (1/2^202)) :
    Box (bundle F - projected A B (c.value p q s)) (maxError p.n q.n e) := by
  have hh := (g.product h false).add (g.product h true)
  have ht := (hh.snap_to (g.exact.fits.minus hf.fits) scale_pos scale_pos
    (by decide : 0 < 2^240) (by decide) (space h.cols) g.residual).close
  rw [sub_mat] at ht
  change Box (_ - (bundle (c.value p q s) - _)) _ at ht
  have he := hf.close.plus ht
  rw [projected,show bundle F - (bundle (c.value p q s) -
      (bundle (fun t => A false * c.value p q s t * (B false)ᵀ) +
       bundle (fun t => A true * c.value p q s t * (B true)ᵀ))) =
     bundle F - (slab s.n c.F).mat (p.times q) s scale +
     ((bundle (fun t => A false * c.value p q s t * (B false)ᵀ) +
       bundle (fun t => A true * c.value p q s t * (B true)ᵀ)) -
       (bundle (c.value p q s) - (slab s.n c.F).mat (p.times q) s scale)) by abel]
  exact he

end
end Theory.KitaevCut.Inset.Machine.Iron.Metal.Relay
