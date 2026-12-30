import InsetRimValid

/-!
# The checked short systems supply the sign hypotheses
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Theory.KitaevCut.Inset.Machine.Iron
open Matrix Ends Ends.Line Ends.Line.Rim Coef
noncomputable section

def Frame.high {I K : Type} [Fintype I] [Fintype K] (p : Frame I) (r : Frame K) (l : Bool) :
    Frame (High l I K) := ((Frame.ord (layers l)).times p).plus r

theorem aligned_grade {s : Shell.Side} {n : ℕ} {l : Bool} (h : Vault.grading s n l) :
    aligned (s.basis n) := by
  intro j hj
  have hz : j.val = s.vacuum := by
    by_contra a
    simp [Shell.Side.basis,a] at hj
  have hs := h.valid.first j
  simpa only [Shell.Side.basis,of_apply,hz,h.2.1,Int.cast_one,mul_one] using hs

theorem polar_grade {s : Shell.Side} {n : ℕ} {l : Bool} (h : Vault.grading s n l) :
    Graded (s.basis n).tag (s.basis n).tag l (s.weighted n) := by
  intro i j
  by_cases ht : s.weighted n i j = 0
  · simp [ht]
  rw [← h.rule i j ht,polarity_flip]
  change polarity (s.odd i) * _ = polarity (s.odd i) * polarity (s.odd j) *
    polarity (s.odd j) * _
  rw [_root_.mul_assoc _ (polarity _) (polarity _),polarity_sq,mul_one]

namespace Rotor
open Metal
def spec (a : Rotor) (n m : ℕ) : Spec (Fin n) (Keys m) where
  a := a.s.basis n
  b := a.engine m
  T := a.T n m
  Y := a.s.weighted n
  l := a.left
  e := eps.val

variable {a : Rotor} {n m : ℕ} {c : Relay} {f : Motion}

theorem Checked.clean (h : a.Checked f c n (88+m)) (hs : Vault.grading a.s n a.left) :
    Clean (a.spec n m) := by
  have hn (b : Bool) : polarity b ≠ 0 := by cases b <;> norm_num [polarity]
  refine ⟨hs.valid,grading hs.valid (fun i => hn _),⟨fun i => hn _,?_,?_⟩,?_,polar_grade hs⟩
  · rintro i ⟨⟩
    rw [show polarity false = 1 by rfl,show neutral () = 1 by rfl,one_mul,one_mul]
    exact h.origin i
  · intro d i j
    rw [show polarity d = sign [d] by cases d <;> rfl]
    exact h.step d i j
  · intro i j
    rw [show polarity true = -1 by rfl,neg_one_mul]
    exact h.reversal i j

end Rotor

variable {s t : Shell.Side} {n k : ℕ}

theorem left_switch (l : Vault.grading s n true) (U : Matrix (Fin k) (Fin k) ℝ) :
    opposite (s.basis n).tag (tensors (s.weighted n) U) := by
  intro x y h
  change s.weighted n x.1 y.1 * U x.2 y.2 ≠ 0 at h
  have a := l.rule x.1 y.1 (left_ne_zero_of_mul h)
  simp only [Shell.Side.basis]
  revert a
  cases s.odd x.1 <;> cases s.odd y.1 <;> norm_num

theorem joint_switch (l : Vault.grading s n true) (r : Vault.grading t k false) :
    switch (s.basis n).tag (t.basis k).tag (tensors (s.weighted n) (t.weighted k)) := by
  intro x y h
  change s.weighted n x.1 y.1 * t.weighted k x.2 y.2 ≠ 0 at h
  have a := l.rule x.1 y.1 (left_ne_zero_of_mul h)
  have b := r.rule x.2 y.2 (right_ne_zero_of_mul h)
  simp only [Shell.Side.basis]
  revert a b
  cases s.odd x.1 <;> cases s.odd y.1 <;> cases t.odd x.2 <;> cases t.odd y.2 <;> norm_num

end
end Theory.KitaevCut.Inset.Machine.Iron
