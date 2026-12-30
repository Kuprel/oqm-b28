import InsetLampRotate

/-!
# Placing the two transition contributions on the extra ports
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Theory.KitaevCut.Inset.Machine.Iron.Metal
open Ends Ends.Basis Ends.Line Matrix Board Minor
noncomputable section
variable {I J N : Type} [Fintype I] [Fintype J] [Fintype N]
    {p : Frame I} {q : Frame J} {s : Frame N}
    {h m n u : ℕ} {A B : Board} {e : ℝ}

theorem fork_ok (ha : Fits (h*m) n A) (hb : Fits (h*m) n B) (hm : 0 < m) :
    Fits (h*width m) n (fork m A B) := by
  have hh (i : ℕ) (hi : i < h*width m) : part m i < h*m :=
    comp_index ((Nat.div_lt_iff_lt_mul (show 0 < width m by unfold width; omega)).mpr hi)
      (Nat.mod_lt _ hm)
  have hbr (i : ℕ) : Fits (h*m) n (branch m i A B) ∧ (branch m i A B).cap ≤ A.cap+B.cap := by
    unfold branch
    split
    · exact ⟨Fits.zero_fit _ _,Nat.zero_le _⟩
    · split
      · exact ⟨ha,Nat.le_add_right ..⟩
      · exact ⟨hb,Nat.le_add_left ..⟩
  constructor
  · intro i hi; exact (hbr i).1.packed _ (hh i hi)
  · intro i hi j hj
    exact ((hbr i).1.limit _ (hh _ hi) _ hj).trans (Int.ofNat_le.mpr (hbr i).2)

theorem fork_vac (A B : Board) (m i j : ℕ) :
    (fork m A B).cell (i*width m) j = 0 := by
  simp [fork,branch,Board.zero]

theorem fork_zero (A B : Board) (i j : ℕ) {k : ℕ} (hk : k < m) :
    (fork m A B).cell (i*width m + (1+k)) j = A.cell (i*m+k) j := by
  have hh : 1+k < width m := by unfold width; omega
  simp [fork,part,branch,Frame.quotient hh,Nat.mul_add_mod_of_lt hh,
    show 1+k ≤ m by omega,Nat.mod_eq_of_lt hk]

theorem fork_one (A B : Board) (i j : ℕ) {k : ℕ} (hk : k < m) :
    (fork m A B).cell (i*width m + (1+(m+k))) j = B.cell (i*m+k) j := by
  have hh : 1+(m+k) < width m := by unfold width; omega
  simp [fork,part,branch,Frame.quotient hh,Nat.mul_add_mod_of_lt hh,
    show ¬1+(m+k) ≤ m by omega,Nat.mod_eq_of_lt hk]

def forkPair [DecidableEq J] (a : Basis J) (X Y : Matrix I J ℝ) :=
  X * a.ports.child false + Y * a.ports.child true

theorem fork_near [DecidableEq J] (a : Basis J) {X Y : N → Matrix I J ℝ}
    (ha : Near (p.times q) s A u (bundle X) e) (hb : Near (p.times q) s B u (bundle Y) e)
    (hm : 0 < q.n) (he : 0 ≤ e) :
    Near (p.times q.extra) s (fork q.n A B) u (bundle fun t => forkPair a (X t) (Y t)) e := by
  refine ⟨fork_ok ha.fits hb.fits hm,ha.scale,?_⟩
  rintro ⟨i,(_|⟨d,j⟩)⟩ t
  · change |forkPair a (X t) (Y t) i (.inl _) -
      (((fork q.n A B).cell (p.val i * width q.n + 0) (s.val t)):ℝ)/u| ≤ e
    rw [add_zero,fork_vac]
    simpa [forkPair,ports,Matrix.mul_apply] using he
  · cases d
    · have hv : q.extra.val (.inr (false,j)) = 1 + q.val j := by
        simp [Frame.extra,Frame.plus,Frame.single,Frame.bit,Frame.times]
      change |forkPair a (X t) (Y t) i (.inr (false,j)) -
        (((fork q.n A B).cell (p.val i * width q.n + q.extra.val (.inr (false,j))) (s.val t)):ℝ)/u| ≤ e
      rw [hv,fork_zero _ _ _ _ (q.bound j)]
      simpa [forkPair,ports,Matrix.mul_apply,bundle,Board.mat,Frame.times] using ha.close (i,j) t
    · have hv : q.extra.val (.inr (true,j)) = 1 + (q.n + q.val j) := by
        simp [Frame.extra,Frame.plus,Frame.single,Frame.bit,Frame.times]
      change |forkPair a (X t) (Y t) i (.inr (true,j)) -
        (((fork q.n A B).cell (p.val i * width q.n + q.extra.val (.inr (true,j))) (s.val t)):ℝ)/u| ≤ e
      rw [hv,fork_one _ _ _ _ (q.bound j)]
      simpa [forkPair,ports,Matrix.mul_apply,bundle,Board.mat,Frame.times] using hb.close (i,j) t

end
end Theory.KitaevCut.Inset.Machine.Iron.Metal
