import ReachLocal

/-!
# Fourier bounds for an arbitrary translated flip
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Reach
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn PinRow Hinge Shade Arrow
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {x y w : Vec n}

/-- Both signs are needed because translation changes Fourier signs. -/
def Under (x y : Vec n) := 0 ≤ x ∧ Fourier (y+x) ∧ Fourier (y-x)

theorem self_under (hx : Cone x) : Under x x := by
  unfold Under
  rw [sub_self]
  exact ⟨hx.1,hx.2.add hx.2,nil n⟩

theorem Under.test (h : Under x y) (hw : Fourier w) : w ⬝ᵥ x ≤ w ⬝ᵥ y := by
  have e := hw.dot h.2.2
  rwa [dotProduct_sub,sub_nonneg] at e

theorem move_sum (F : ∀ n, Mat n) (i : ℕ) (x y : Vec n) :
    move F i (x+y) = move F i x + move F i y ∧
      move F i (x-y) = move F i x - move F i y := by
  induction n generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases i with
    | zero => exact ⟨mulVec_add _ _ _,mulVec_sub _ _ _⟩
    | succ i =>
      constructor
      · funext a
        cases a with
        | inl a => exact congrFun (ih i (kept x) (kept y)).1 a
        | inr a => exact congrFun (ih i (added x) (added y)).1 a
      · funext a
        cases a with
        | inl a => exact congrFun (ih i (kept x) (kept y)).2 a
        | inr a => exact congrFun (ih i (added x) (added y)).2 a

theorem move_control (F : ∀ n, Mat n)
    (hf : ∀ {n} {z : Vec n}, Fourier z → Fourier (z + F n *ᵥ z) ∧ Fourier (z - F n *ᵥ z))
    (i : ℕ) (hx : Fourier x) : Fourier (x + move F i x) ∧ Fourier (x - move F i x) := by
  induction n generalizing i with
  | zero =>
    change Fourier (x+x) ∧ Fourier (x-x)
    rw [sub_self]
    exact ⟨hx.add hx,nil _⟩
  | succ n ih =>
    cases i with
    | zero => exact hf hx
    | succ i =>
      obtain ⟨ha,hb⟩ := (split_iff _).mp hx
      have hu := ih i ha
      have hv := ih i hb
      rw [(move_sum ..).1] at hu
      rw [(move_sum ..).2] at hv
      rw [split_iff,split_iff (x - _),sum_kept,sum_added,diff_kept,diff_added,
        (move_rest ..).1,(move_rest ..).2]
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
      · convert hu.1 using 1;abel
      · convert hv.1 using 1;abel
      · convert hu.2 using 1;abel
      · convert hv.2 using 1;abel

theorem Under.move (h : Under x y) (F : ∀ n, Mat n)
    (hp : ∀ {n} {z : Vec n}, 0 ≤ z → 0 ≤ F n *ᵥ z)
    (hf : ∀ {n} {z : Vec n}, Fourier z → Fourier (z + F n *ᵥ z) ∧ Fourier (z - F n *ᵥ z))
    (i : ℕ) : Under (move F i x) y := by
  have ha := move_control F hf i h.2.1
  have hb := move_control F hf i h.2.2
  rw [(move_sum ..).1] at ha
  rw [(move_sum ..).2] at hb
  refine ⟨move_pos F hp i h.1,?_,?_⟩
  · apply Fourier.halve
    convert ha.1.add hb.2 using 1;module
  · apply Fourier.halve
    convert ha.2.add hb.1 using 1;module

theorem Under.bit (h : Under x y) (i : ℕ) : Under (bit i x) y :=
  h.move T T_pos Fourier.single i

theorem Under.pair (h : Under x y) (i : ℕ) : Under (pair i x) y :=
  h.move J J_pos Fourier.double i

end
end Theory.KitaevCut.Reach
