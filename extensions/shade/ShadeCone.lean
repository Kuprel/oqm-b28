import HingeReturn

/-!
# A cone defined by successive sums and differences
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Shade
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

def Fourier : ∀ {n}, Vec n → Prop :=
  @Nat.rec (fun n => Vec n → Prop) (fun x => 0 ≤ x (vac 0))
    (fun _ F x => F (kept x + added x) ∧ F (kept x - added x))

theorem split_iff (x : Vec (n+1)) :
    Fourier x ↔ Fourier (kept x + added x) ∧ Fourier (kept x - added x) := Iff.rfl

variable {x y : Vec n} {u : Vec (n+1)}

theorem Fourier.add (hx : Fourier x) (hy : Fourier y) : Fourier (x+y) := by
  induction n with
  | zero => exact add_nonneg hx hy
  | succ n ih =>
    obtain ⟨xa,xb⟩ := (split_iff _).mp hx
    obtain ⟨ya,yb⟩ := (split_iff _).mp hy
    apply (split_iff _).mpr
    change Fourier ((kept x + kept y) + (added x + added y)) ∧
      Fourier ((kept x + kept y) - (added x + added y))
    rw [add_add_add_comm,add_sub_add_comm]
    exact ⟨ih xa ya,ih xb yb⟩

theorem Fourier.scale (hx : Fourier x) (ha : 0 ≤ a) : Fourier (a • x) := by
  induction n with
  | zero => exact mul_nonneg ha hx
  | succ n ih =>
    obtain ⟨xa,xb⟩ := (split_iff _).mp hx
    apply (split_iff _).mpr
    change Fourier (a • kept x + a • added x) ∧ Fourier (a • kept x - a • added x)
    rw [← smul_add,← smul_sub]
    exact ⟨ih xa,ih xb⟩

theorem Fourier.halve (hx : Fourier ((2:ℝ) • x)) : Fourier x := by
  have h := hx.scale (by norm_num : 0 ≤ (1/2:ℝ))
  rwa [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at h

theorem Fourier.top (hu : Fourier u) : Fourier (kept u) := by
  obtain ⟨ha,hb⟩ := (split_iff _).mp hu
  apply Fourier.halve
  rw [show (2:ℝ) • kept u = kept u + added u + (kept u - added u) by module]
  exact ha.add hb

theorem nil (n : ℕ) : Fourier (0 : Vec n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change Fourier ((0:Vec n) + 0) ∧ Fourier ((0:Vec n) - 0)
    simp [ih]

theorem all (n : ℕ) : Fourier (free n) := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    change Fourier (free n + free n) ∧ Fourier (free n - free n)
    rw [sub_self]
    exact ⟨ih.add ih,nil n⟩

theorem halves_dot (u v : Vec (n+1)) :
    u ⬝ᵥ v = kept u ⬝ᵥ kept v + added u ⬝ᵥ added v := dot_sum _ _

theorem Fourier.dot (hx : Fourier x) (hy : Fourier y) : 0 ≤ x ⬝ᵥ y := by
  induction n with
  | zero =>
    change 0 ≤ ∑ i : Unit, x i * y i
    simpa [vac] using (show 0 ≤ x (vac 0) * y (vac 0) from mul_nonneg hx hy)
  | succ n ih =>
    obtain ⟨xa,xb⟩ := (split_iff _).mp hx
    obtain ⟨ya,yb⟩ := (split_iff _).mp hy
    have ha := ih xa ya
    have hb := ih xb yb
    rw [halves_dot]
    simp only [dotProduct_add,add_dotProduct,dotProduct_sub,sub_dotProduct] at ha hb
    linarith only [ha,hb]

end
end Theory.KitaevCut.Shade
