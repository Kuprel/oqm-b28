import CutPin
import Kitaev.Cut.Transitions

/-!
# Removing the last pin

The positive vector for this charge has a positive signed eigenvalue.
Successive values of that eigenvalue strictly increase with length.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Splice
open Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}

def arm (e : ℝ) (n : ℕ) : Mat n := D e n + L n
def other (e : ℝ) (n : ℕ) : Mat n := D e n + T n

theorem arm_zero (e : ℝ) : arm e 0 = e • (1 : Mat 0) := by
  rw [arm,D,L]; module

theorem arm_succ (e : ℝ) (n : ℕ) :
    arm e (n+1) = P e 1 (arm e n) (T n) := by
  rw [arm,D,L,arm,P,P]
  erw [fromBlocks_add]
  rw [add_zero]
  have h : (-D e n - (2:ℝ) • T n) + -L n = -(D e n + L n) - (2:ℝ) • T n := by abel
  rw [h]

theorem has_site (he : 0 < e) (n : ℕ) :
    ∃ Y, Site e (arm e n) (T n) Y := by
  induction n with
  | zero =>
    rw [arm_zero]
    have sub (x y : Cube 0) : x = y := Subsingleton.elim (α := Unit) x y
    refine ⟨0,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp
    · simp [T]
    · simp [T]
    · simp only [T,mul_one,one_mul,sub_zero];module
    · intro x y;rw [sub x y];simp [T]
    · intro x y;simp
    · intro v;simpa using dot_self_nonneg v
    · intro x y h;exact absurd (sub x y) h
    · rintro S ⟨x,hx⟩ _
      exact eq_univ_of_forall fun y => sub x y ▸ hx
  | succ n ih =>
    obtain ⟨Y,h⟩ := ih
    rw [arm_succ]
    exact ⟨_,h.step he⟩

theorem exists_arm (he : 0 < e) (n : ℕ) : ∃ u s, Good (arm e n) u s := by
  obtain ⟨_,h⟩ := has_site he n
  exact exists_good h.dsym h.neg h.conn

theorem arm_positive (he : 0 < e) {u : Cube n → ℝ} (hu : Good (arm e n) u s) :
    ∀ i, 0 < u i := by
  obtain ⟨_,h⟩ := has_site he n
  exact hu.pos h.neg h.conn

theorem arm_unique (he : 0 < e) {u v : Cube n → ℝ}
    (hu : Good (arm e n) u s) (hv : Good (arm e n) v t) : s = t := by
  obtain ⟨_,h⟩ := has_site he n
  exact eig_unique h.dsym (arm_positive he hu) hv.nonneg hv.ne hu.eig hv.eig

def first (v : Cube (n+1) → ℝ) : Cube n → ℝ := fun x => v (Sum.inl x)
def second (v : Cube (n+1) → ℝ) : Cube n → ℝ := fun x => v (Sum.inr x)

theorem arm_left (v : Cube (n+1) → ℝ) (e : ℝ) :
    first (arm e (n+1) *ᵥ v) = arm e n *ᵥ first v + e • second v := by
  rw [arm_succ,P]
  erw [fromBlocks_mulVec]
  simp only [one_mul,smul_mulVec,one_mulVec]
  rfl

theorem growth (he : 0 < e) {u : Cube n → ℝ} {v : Cube (n+1) → ℝ}
    (hu : Good (arm e n) u s) (hv : Good (arm e (n+1)) v t) :
    (t-s) * (u ⬝ᵥ first v) = e * (u ⬝ᵥ second v) := by
  obtain ⟨_,h⟩ := has_site he n
  have a := arm_left v e
  rw [hv.eig] at a
  change t • first v = _ at a
  have b := congrArg (fun w => u ⬝ᵥ w) a
  rw [dotProduct_smul,dotProduct_add,symm_dot h.dsym,hu.eig,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at b
  linarith

theorem grow (he : 0 < e) {u : Cube n → ℝ} {v : Cube (n+1) → ℝ}
    (hu : Good (arm e n) u s) (hv : Good (arm e (n+1)) v t) : s < t := by
  have h := arm_positive he hu
  have k := arm_positive he hv
  have a : 0 < u ⬝ᵥ first v := Finset.sum_pos
    (fun i _ => mul_pos (h i) (k (Sum.inl i))) Finset.univ_nonempty
  have b : 0 < u ⬝ᵥ second v := Finset.sum_pos
    (fun i _ => mul_pos (h i) (k (Sum.inr i))) Finset.univ_nonempty
  exact sub_pos.mp (pos_of_mul_pos_left ((growth he hu hv).symm ▸ mul_pos he b) a.le)

def singles : ∀ n, (Cube n → ℝ) → ℝ :=
  Nat.rec (motive := fun n => (Cube n → ℝ) → ℝ) (fun _ => 0)
    (fun n f u => second u (vac n) + f (first u))

theorem vacuum (e : ℝ) (n : ℕ) (u : Cube n → ℝ) :
    (arm e n *ᵥ u) (vac n) = e * (u (vac n) + singles n u) := by
  induction n with
  | zero =>
    rw [arm_zero,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]
    change _ = e * (_ + 0)
    rw [add_zero]
  | succ n ih =>
    change first (arm e (n+1) *ᵥ u) (vac n) =
      e * (first u (vac n) + (second u (vac n) + singles n (first u)))
    rw [arm_left,Pi.add_apply,ih,Pi.smul_apply,smul_eq_mul]
    ring

theorem singles_nonneg (n : ℕ) (u : Cube n → ℝ) (hu : ∀ i, 0 ≤ u i) :
    0 ≤ singles n u := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (hu (Sum.inr _)) (ih (first u) fun i => hu (Sum.inl i))

theorem ratio (he : 0 < e) {u : Cube n → ℝ} (hu : Good (arm e n) u s) :
    s = e * (1 + singles n u / u (vac n)) := by
  have h := vacuum e n u
  rw [hu.eig,Pi.smul_apply,smul_eq_mul] at h
  have hn := (arm_positive he hu (vac n)).ne'
  field_simp
  linarith

theorem signed_lower (he : 0 < e) {u : Cube n → ℝ} (hu : Good (arm e n) u s) : e ≤ s := by
  rw [ratio he hu]
  exact le_mul_of_one_le_right he.le (le_add_of_nonneg_right
    (div_nonneg (singles_nonneg n u hu.nonneg) (hu.nonneg _)))

end
end Theory.KitaevCut.Splice
