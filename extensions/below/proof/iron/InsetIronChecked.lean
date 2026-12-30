import InsetIronSquare

/-!
# Reading a checked set of storage rows
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048
namespace Theory.KitaevCut.Inset.Machine.Iron.Storage
open Matrix Minor
noncomputable section

variable {s : Storage} {I : Type} [Fintype I] {p : Frame I} {n : ℕ}

theorem Checked.inside (h : s.Checked n) (i : ℕ) (hi : i < n) :
    ((((Board.checkRaw (width n) radius s.P i = true ∧ Board.checkRaw n radius s.K i = true) ∧
    Board.checkRaw n radius s.D i = true) ∧ Board.checkRaw (width n) radius s.E i = true) ∧
    Board.checkRaw n radius s.F i = true) ∧ symmetricRow n (s.store n) i = true := by
  simpa only [Storage.input,Bool.and_eq_true] using h.input i hi

theorem Checked.outside (h : s.Checked n) (i : ℕ) (hi : i < width n) :
    Board.checkRaw (width n) radius s.Q i = true ∧ Board.checkRaw (width n) radius s.C i = true := by
  simpa only [Storage.output,Bool.and_eq_true] using h.output i hi

theorem Checked.fp (h : s.Checked n) : Board.Fits n (width n) (s.root n) :=
  fit_slab (fun _ hi => (h.inside _ hi).1.1.1.1.1)
theorem Checked.fk (h : s.Checked n) : Board.Fits n n (s.cost n) :=
  fit_slab (fun _ hi => (h.inside _ hi).1.1.1.1.2)
theorem Checked.fd (h : s.Checked n) : Board.Fits n n (s.store n) :=
  fit_slab (fun _ hi => (h.inside _ hi).1.1.1.2)
theorem Checked.fe (h : s.Checked n) : Board.Fits n (width n) (s.image n) :=
  fit_slab (fun _ hi => (h.inside _ hi).1.1.2)
theorem Checked.ff (h : s.Checked n) : Board.Fits n n (s.low n) :=
  fit_slab (fun _ hi => (h.inside _ hi).1.2)
theorem Checked.fq (h : s.Checked n) : Board.Fits (width n) (width n) (s.result n) :=
  fit_slab (fun _ hi => (h.outside _ hi).1)
theorem Checked.fc (h : s.Checked n) : Board.Fits (width n) (width n) (s.high n) :=
  fit_slab (fun _ hi => (h.outside _ hi).2)

def held (s : Storage) (p : Frame I) := (s.store p.n).mat p p scale
def testMat (s : Storage) (p : Frame I) := (s.result p.n).mat p.extra p.extra scale

theorem Checked.sym (h : s.Checked p.n) : (s.held p)ᵀ = s.held p :=
  symmetric p (s.store p.n) _ (fun i hi => (h.inside i hi).2)

theorem Checked.precise (h : s.Checked p.n) : Near p p (s.store p.n) scale (s.held p) 0 :=
  Near.pure h.fd scale_pos

theorem factor_range (hn : n ≤ 4096) :
    4*(n*radius*radius+scale*(radius+gap)) ≤ radix := by
  exact le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
    (Nat.mul_le_mul_right radius (Nat.mul_le_mul_right radius hn)) _)) (by decide)

theorem product_range (hn : n ≤ 4096) :
    4*(n*(radius+radius)*radius+scale*radius) ≤ radix ∧
    4*(n*radius*radius+scale*(radius+(radius+radius))) ≤ radix := by
  constructor
  · exact le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
      (Nat.mul_le_mul_right radius (Nat.mul_le_mul_right (radius+radius) hn)) _)) (by decide)
  · exact le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
      (Nat.mul_le_mul_right radius (Nat.mul_le_mul_right radius hn)) _)) (by decide)

variable [DecidableEq I]

theorem Checked.safe (h : s.Checked p.n) (hn : p.n ≤ 4096) : Safely (s.held p) :=
  from_factor h.precise h.ff hn h.sym (by positivity) (factor_range hn) h.reserve

theorem Checked.final_safe (h : s.Checked p.n) (hn : p.n ≤ 512)
    {X : Matrix (Ends.Basis.Extra I) (Ends.Basis.Extra I) ℝ} (hs : Xᵀ = X)
    (he : Box (X - s.testMat p) (1/2^64)) : Safely X := by
  have hl : p.extra.n ≤ 4096 := by change width p.n ≤ 4096; unfold width; omega
  exact from_factor (p := p.extra) ⟨h.fq,scale_pos,he⟩ h.fc hl hs le_rfl (factor_range hl) h.guard

end
end Theory.KitaevCut.Inset.Machine.Iron.Storage
