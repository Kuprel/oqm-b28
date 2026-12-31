import TrailForm

/-!
# Normalize a positive eigenvector on the set of singletons
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevPauli.Ring.Trail
open Matrix ManyBitPauli KitaevLimit KitaevBound UnsolvedTargets.Kitaev Set Single Survival Returns Hit Filter
open scoped Topology Fin.CommRing ComplexOrder
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z x y α β d : ℝ}
variable {u v : Config n} {T : Finset (Fin (n+3))}

def average (w : Vec n) : Vec n := fun u => ∑ a, w (roll a u)

theorem average_point (w : Vec n) (i : Fin (n+3)) :
    average w (point i) = ∑ j, w (point j) := by
  unfold average
  let e : Equiv.Perm (Fin (n+3)) := ⟨fun a => i-a,fun a => i-a,
    fun a => sub_sub_cancel _ _,fun a => sub_sub_cancel _ _⟩
  apply Finset.sum_equiv e (fun _ => by simp)
  intro a _
  change w (roll a (point i)) = w (point (i-a))
  have h := roll_point a (i-a)
  rw [show roll a (point i)=point (i-a) by simpa using h]

theorem average_step (α : ℝ) (w : Vec n) :
    Hit.step α (average w) = average (Hit.step α w) := by
  funext u
  unfold average Hit.step
  rw [Pi.smul_apply,smul_eq_mul,kernel_row]
  simp only [Pi.smul_apply,smul_eq_mul,kernel_row,← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  symm
  apply Finset.sum_equiv (Equiv.addRight a) (fun _ => by simp)
  intro j _
  rw [roll_turn]
  rfl

theorem normalized (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    ∃ w : Vec n, mask w = w ∧ Hit.step α (singles n + w) = root α n • (singles n + w) := by
  obtain ⟨u,hu,he⟩ := step_eigen ha n
  let a := ∑ j : Fin (n+3), u (point j)
  have hp : 0 < a := Finset.sum_pos (fun _ _ => hu _) Finset.univ_nonempty
  let q := a⁻¹ • average u
  have hh : Hit.step α q = root α n • q := by
    rw [show q=a⁻¹ • average u from rfl,step_smul,average_step,he,smul_comm]
    have h0 (c : ℝ) : average (c • u) = c • average u := by
      funext i
      simp [average,Finset.mul_sum]
    rw [h0]
  have hd : singles n + mask q = q := by
    ext i
    rcases single_cases i with ⟨j,rfl⟩|hi
    · simp only [Pi.add_apply,single_point,mask_point,add_zero,q,Pi.smul_apply,
        smul_eq_mul,average_point]
      exact (inv_mul_cancel₀ hp.ne').symm
    simp [mask,hi]
  exact ⟨mask q,mask_idem _,by rwa [hd]⟩

theorem orthogonal {w : Vec n} (hw : mask w = w) : singles n ⬝ᵥ w = 0 := by
  rw [singles_dot,← hw]
  simp [mask_point]

theorem single_norm (n : ℕ) : singles n ⬝ᵥ singles n = ((n+3:ℕ):ℝ) := by
  simp [singles_dot,single_point]

theorem single_eval (ha : α ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    singles n ⬝ᵥ Hit.step α (singles n) = (1-(1-2*α)^2)*((n+3:ℕ):ℝ) - (2*α)^2 := by
  have h := one_step ha n
  rw [f_one,one_mul,term] at h
  rw [singles_dot]
  have hh (i : Fin (n+3)) : Hit.step α (singles n) (point i) =
      1-(1-2*α)^2-(2*α)^2/((n+3:ℕ):ℝ) := ((piece_inv α n 0).common i).trans h
  simp only [hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end
end Theory.KitaevPauli.Ring.Trail
