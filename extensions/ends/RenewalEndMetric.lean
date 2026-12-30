import RenewalEndData

/-!
# Bounding the right metric

An upper and a lower storage test give the window on the full word
space. On one parity the same lower test applies after adding a
right symbol supported on opposite signs.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix Galerkin Transfer
noncomputable section

variable {I J L R : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype R]
variable {a : Side I L} {b : Side J R} {H F H₀ : Matrix J J ℝ}
variable {m P r s : ℝ} {u : Series} {j : ℕ}

def cost (a : Side I L) (b : Side J R) (j : ℕ) (r : ℝ) (u : Series)
    (K : Matrix I I ℝ) (H : Matrix J J ℝ) : ℝ :=
  nodes (depth j) (value (states a b (depth j) (coord r u)) K H)

def Stores (b : Side J R) (H : Matrix J J ℝ) : Prop :=
  ∃ F, F.PosSemidef ∧ (test b.ports H F).PosSemidef

theorem unit_cost (ha : Sound a true) (hb : Sound b false) (hu : Short j u) (r : ℝ) :
    cost a b j r u (unitForm a.vac) (unitForm b.vac) = amp r u ^ 2 := by
  rw [cost,states,extracted ha.read hb.read (weighted_stops hu r),energy hu]

omit [Fintype L] [Fintype R] in
theorem diff_cost (a : Side I L) (b : Side J R) (j : ℕ) (r : ℝ) (u : Series)
    (K : Matrix I I ℝ) (H F : Matrix J J ℝ) :
    cost a b j r u K (H-F) = cost a b j r u K H - cost a b j r u K F := by
  have hv : ∀ X : Word → Matrix I J ℝ, value X K (H-F) = value X K H - value X K F :=
    fun X => by funext w; simp only [value,box_sub_right,Pi.sub_apply]
  rw [cost,hv,nodes_sub]
  rfl

omit [Fintype L] [Fintype R] in
theorem scale_cost (a : Side I L) (b : Side J R) (j : ℕ) (r : ℝ) (u : Series)
    (K : Matrix I I ℝ) (H : Matrix J J ℝ) (m : ℝ) :
    cost a b j r u K (m • H) = m * cost a b j r u K H := by
  have hv : ∀ X : Word → Matrix I J ℝ, value X K (m • H) = m • value X K H :=
    fun X => by funext w; simp only [value,box_scalar_right,Pi.smul_apply,smul_eq_mul]
  rw [cost,hv,nodes_smul]
  rfl

theorem cost_nn (ha : Sound a true) (hb : Sound b false) (ht : Stores b H)
    (j : ℕ) (r : ℝ) (u : Series) :
    0 ≤ cost a b j r u (unitForm a.vac) H := by
  obtain ⟨F,hf,ht⟩ := ht
  exact right a.ports ht hf (unit_nn a.vac) (states_short a b _ _) (states_link ha hb _ _)

theorem cost_min (ha : Sound a true) (hb : Sound b false)
    (ht : Stores b (H - m • unitForm b.vac)) (hu : Short j u) (r : ℝ) :
    m * amp r u ^ 2 ≤ cost a b j r u (unitForm a.vac) H := by
  have h := cost_nn ha hb ht j r u
  rwa [diff_cost,scale_cost,unit_cost ha hb hu,sub_nonneg] at h

theorem cost_max (ha : Sound a true) (hb : Sound b false)
    (ht : Stores b (P • unitForm b.vac - H)) (hu : Short j u) (r : ℝ) :
    cost a b j r u (unitForm a.vac) H ≤ P * amp r u ^ 2 := by
  have h := cost_nn ha hb ht j r u
  rwa [diff_cost,scale_cost,unit_cost ha hb hu,sub_nonneg] at h

theorem cost_min_pure (ha : Sound a true) (hb : Sound b false)
    (ht : Stores b (H₀ - m • unitForm b.vac)) (ho : OffBlock b.tag (H - H₀))
    (hu : Short j u) (hh : Pure s u) (r : ℝ) :
    m * amp r u ^ 2 ≤ cost a b j r u (unitForm a.vac) H := by
  have hz : cost a b j r u (unitForm a.vac) (H-H₀) = 0 := by
    rw [cost,states,off_zero ha.read hb.grade (hh.weight r) _ ho,node_sum]
    simp
  rw [diff_cost,sub_eq_zero] at hz
  rw [hz]
  exact cost_min ha hb ht hu r

theorem cost_window (ha : Sound a true) (hb : Sound b false)
    (ht : Stores b (H - m • unitForm b.vac)) (ht' : Stores b (P • unitForm b.vac - H))
    {A : Series → Series} (hid : ∀ {j : ℕ} {u : Series}, Short j u →
      pair r (A u) u = cost a b j r u (unitForm a.vac) H) :
    Window r m P A := by
  intro j u hu
  rw [hid hu,pair_self (hu.weighted r)]
  exact ⟨cost_min ha hb ht hu r,cost_max ha hb ht' hu r⟩

end
end Theory.KitaevCut.Renewal.Ends
