import InsetOddMaps

/-!
# Soundness of the integer checks
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Theory.KitaevCut.Inset.Machine.Odd
open Guard Shell Matrix KitaevCheck Vault
noncomputable section

def store (n : ℕ) (w : Pieces) : Matrix (State (Fin n)) (State (Fin n)) ℝ :=
  Matrix.of fun i j => (w.pot ((state n).val i) ((state n).val j) : ℝ) / u

theorem align {n k : ℕ} {A B : Rect} (h : cmp (2*n) k A B) : cmp (n+n) k A B := by
  rwa [← two_mul]

theorem verify {n : ℕ} {s : Side} {w : Pieces} (h : 0 < s.unit) (hn : n ≤ 2700)
    (c : Correct n s w) : Controls (s.basis n) (s.weighted n) (store n w) := by
  have hf : 0 < f s := by unfold f t u; positivity
  have P : Reads (state n) (state n) (store n w) w.pot u := fun _ _ => rfl
  have Q : Reads (state n) (state n) (store n w + pay (s.basis n)) (cost n s w) u :=
    P.plus (out s n)
  have R := (hub_ok s n h).change (align c.root)
  have C := (limb_ok s n h false).change (align c.left)
  have D := (limb_ok s n h true).change (align c.right)
  have L := (double (n:=n) (unit s h) (wt s h)).change (align c.init)
  have r := mul R.tr ((mul P R).change (align c.rP))
  have a := mul C.tr ((mul Q C).change (align c.lQ))
  have b := mul D.tr ((mul Q D).change (align c.vQ))
  have l := mul L.tr ((mul P L).change (align c.iP))
  constructor
  · have z := (((a.plus b).minus r).minus (price s h)).change c.bulk
    unfold balance Ends.pull
    rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
    apply psd hf _ z c.fbulk
    simp [Ends.Basis.Extra]; omega
  · have z := (l.plus (border s n h)).change c.bound
    unfold lid Ends.pull first
    rw [Matrix.mul_assoc]
    apply psd hf _ z c.fbound
    simp; omega

end
end Theory.KitaevCut.Inset.Machine.Odd
