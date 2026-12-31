import ArrowReturn

/-!
# Local masks and translated flips on the recursive cube
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Reach
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

noncomputable def lamp : ∀ {n}, ℕ → Vec n :=
  @Nat.rec (fun n => ℕ → Vec n) (fun _ => 0)
    (fun _ f i => match i with
      | 0 => Sum.elim (fun _ => 0) (fun _ => 1)
      | j+1 => Sum.elim (f j) (f j))

def selectAt (i : ℕ) (x : Vec n) : Vec n := fun a => lamp i a * x a

noncomputable def move (F : ∀ n, Mat n) : ∀ {n}, ℕ → Vec n → Vec n :=
  @Nat.rec (fun n => ℕ → Vec n → Vec n) (fun _ x => x)
    (fun n f i x => match i with
      | 0 => F (n+1) *ᵥ x
      | j+1 => Sum.elim (f j (kept x)) (f j (added x)))

abbrev bit {n : ℕ} (i : ℕ) (x : Vec n) := move T i x
abbrev pair {n : ℕ} (i : ℕ) (x : Vec n) := move J i x

variable {x y : Vec n} {v : Vec (n+1)}

theorem lamp_range (i : ℕ) (a : Cube n) : lamp i a = 0 ∨ lamp i a = 1 := by
  induction n generalizing i with
  | zero => exact Or.inl rfl
  | succ n ih =>
    cases i with
    | zero => cases a with
      | inl _ => exact Or.inl rfl
      | inr _ => exact Or.inr rfl
    | succ i => cases a with
      | inl a => exact ih i a
      | inr a => exact ih i a

theorem lamp_bounds (i : ℕ) (a : Cube n) : 0 ≤ lamp i a ∧ lamp i a ≤ 1 :=
  (lamp_range i a).elim (fun h => by rw [h];norm_num) (fun h => by rw [h];norm_num)

theorem lamp_vac (n i : ℕ) : lamp i (vac n) = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem select_zero (v : Vec (n+1)) :
    kept (selectAt 0 v) = 0 ∧ added (selectAt 0 v) = added v := by
  constructor <;> funext a
  · exact zero_mul _
  · exact one_mul _

theorem select_succ (i : ℕ) (v : Vec (n+1)) :
    kept (selectAt (i+1) v) = selectAt i (kept v) ∧
    added (selectAt (i+1) v) = selectAt i (added v) := ⟨rfl,rfl⟩

theorem move_start (F : ∀ n, Mat n) (h : F 0 = 1) (x : Vec n) :
    move F 0 x = F n *ᵥ x := by
  cases n with
  | zero => rw [h,one_mulVec];rfl
  | succ n => rfl

theorem move_rest (F : ∀ n, Mat n) (i : ℕ) (v : Vec (n+1)) :
    kept (move F (i+1) v) = move F i (kept v) ∧
    added (move F (i+1) v) = move F i (added v) := ⟨rfl,rfl⟩

theorem cmp_halves {v w : Vec (n+1)} (hu : kept v ≤ kept w) (hd : added v ≤ added w) :
    v ≤ w := by
  rintro (a|a)
  · exact hu a
  · exact hd a

theorem keep_pos (hv : 0 ≤ v) : 0 ≤ kept v := fun a => hv (Sum.inl a)
theorem add_pos (hv : 0 ≤ v) : 0 ≤ added v := fun a => hv (Sum.inr a)

theorem T_pos (hx : 0 ≤ x) : 0 ≤ T n *ᵥ x := by
  cases n with
  | zero => rwa [T,one_mulVec]
  | succ n =>
    apply cmp_halves
    · rw [(halves_T _).1];exact add_pos hx
    · rw [(halves_T _).2];exact keep_pos hx

theorem J_pos (hx : 0 ≤ x) : 0 ≤ J n *ᵥ x := by
  cases n with
  | zero => rwa [J,one_mulVec]
  | succ n =>
    apply cmp_halves
    · rw [(halves_J _).1];exact T_pos (add_pos hx)
    · rw [(halves_J _).2];exact T_pos (keep_pos hx)

theorem move_pos (F : ∀ n, Mat n)
    (hf : ∀ {n} {z : Vec n}, 0 ≤ z → 0 ≤ F n *ᵥ z) (i : ℕ) (hx : 0 ≤ x) :
    0 ≤ move F i x := by
  induction n generalizing i with
  | zero => exact hx
  | succ n ih =>
    cases i with
    | zero => exact hf hx
    | succ i => exact cmp_halves (ih i (keep_pos hx)) (ih i (add_pos hx))

end
end Theory.KitaevCut.Reach
