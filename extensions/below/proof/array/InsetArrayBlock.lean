import InsetArraySlice

/-!
# Meaning of the three large arrays

The witness is read at its exact dyadic value. The two intermediate
arrays and the comparison to the target have separate error estimates.
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 4096
namespace Theory.KitaevCut.Inset.Machine.Iron
open Ends.Line Matrix Minor Board
noncomputable section

theorem room {k : ℕ} (hk : k ≤ 65536) :
    4 * (k * radius * radius + scale * radius) ≤ radix :=
  le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
    (Nat.mul_le_mul_right radius (Nat.mul_le_mul_right radius hk)) _)) (by decide)

theorem cap_value (n : ℕ) (X : Guard.Rows) : limit (slab n X) scale = 2^24 := by
  norm_num [limit,slab,raw,radius,scale]

namespace Metal.Block
variable {h q n : ℕ} {b : Block}

theorem Checked.read (g : b.Checked h q n) (i : ℕ) (hi : i < h*q) :
    ((((checkRaw n radius b.W i = true ∧ checkRaw n radius b.U i = true) ∧
      checkRaw n radius b.E i = true) ∧ checkRaw n radius b.H i = true) ∧
      (slab n b.W).check n (2^240) i = true) ∧
      ((slab n b.E).sub (slab n b.H)).check n (2^100) i = true := by
  simpa only [Block.coeff,Bool.and_eq_true] using g.coeff i hi

theorem Checked.fw (g : b.Checked h q n) : Fits (h*q) n (slab n b.W) :=
  fit_slab (fun i hi => (g.read i hi).1.1.1.1.1)
theorem Checked.fu (g : b.Checked h q n) : Fits (h*q) n (slab n b.U) :=
  fit_slab (fun i hi => (g.read i hi).1.1.1.1.2)
theorem Checked.fe (g : b.Checked h q n) : Fits (h*q) n (slab n b.E) :=
  fit_slab (fun i hi => (g.read i hi).1.1.1.2)
theorem Checked.fh (g : b.Checked h q n) : Fits (h*q) n (slab n b.H) :=
  fit_slab (fun i hi => (g.read i hi).1.1.2)
theorem Checked.fg (g : b.Checked h q n) : Fits n n (slab n b.G) :=
  fit_slab (fun i hi => by have ht := g.gram i hi; rw [Block.gram,Bool.and_eq_true] at ht; exact ht.1)
theorem Checked.fd (g : b.Checked h q n) : Fits h h (slab h b.D) :=
  fit_slab (fun i hi => by have ht := g.cost i hi; rw [Bool.and_eq_true] at ht; exact ht.1)
theorem Checked.fq (g : b.Checked h q n) : Fits q q (slab q b.Q) := fit_slab g.dual

variable {I J N : Type} [Fintype I] [Fintype J] [Fintype N]
    (b : Block) (p : Frame I) (r : Frame J) (s : Frame N)

def witness := slice ((slab s.n b.W).mat (p.times r) s scale)
def target := slice ((slab s.n b.H).mat (p.times r) s scale)
def energy := (slab s.n b.G).mat s s scale

variable {b p r s}

theorem Checked.exact (g : b.Checked p.n r.n s.n) :
    Near (p.times r) s (slab s.n b.W) scale (bundle (b.witness p r s)) 0 := by
  have h := Near.pure (p := p.times r) (q := s) g.fw scale_pos
  convert h using 1
  ext ⟨i,j⟩ t
  rfl

theorem Checked.tight (g : b.Checked p.n r.n s.n) :
    Box ((slab s.n b.E).mat (p.times r) s scale - bundle (b.target p r s)) (1/2^124) := by
  have ht := (g.fe.minus g.fh).checked (r := 2^100) (by decide) (by decide)
    (by change 4*(radius+radius) ≤ radix; decide) (fun i hi => (g.read i hi).2)
  have hv := bounded (p.times r) s _ scale ht
  rw [sub_mat] at hv
  exact hv.weaken (by norm_num [scale])

end Metal.Block
end
end Theory.KitaevCut.Inset.Machine.Iron
