import ZoneDecide
import Kitaev.Cut.Level

/-! Integer upper bounds on the two Lipschitz factors and on the resulting noise charge. -/
set_option autoImplicit false
namespace Theory.KitaevCut.Zone
noncomputable section
open Pack
def cut (D p q : ℕ) : ℕ :=
  cond (Nat.ble (Nat.sub p q) D) (Nat.sub p q) D
def U (D p q : ℕ) : ℕ := Nat.sub (Nat.mul 2 D) (cut D p q)
def V (D p q : ℕ) : ℕ := Nat.sub D (cut D p q)

theorem cut_eq (D p q : ℕ) : cut D p q = min (p-q) D := by
  unfold cut
  cases e : Nat.ble (p-q) D with
  | true => exact (min_eq_left (Nat.le_of_ble_eq_true e)).symm
  | false =>
    have : ¬ p-q ≤ D := fun h => by rw [Nat.ble_eq_true_of_le h] at e; cases e
    exact (min_eq_right (show D ≤ p-q by omega)).symm

theorem cut_le {A D p q : ℕ} {m : ℝ} (hp : 0 < D)
    (h : (p:ℝ)-q ≤ 800*m-A) :
    (cut D p q:ℝ)/D ≤ ramp (A/800) (D/800) m := by
  rw [cut_eq, ramp]
  have hD : (0:ℝ) < D := by exact_mod_cast hp
  rcases le_total p q with z | z
  · rw [Nat.sub_eq_zero_of_le z, min_eq_left (Nat.zero_le _), Nat.cast_zero, zero_div]
    exact le_max_left _ _
  refine le_trans (le_min ?_ ?_) (le_max_right _ _)
  · exact (div_le_one hD).mpr (by exact_mod_cast min_le_right _ _)
  · have l : (↑(min (p-q) D):ℝ) ≤ (p:ℝ)-q := by
      rw [← Nat.cast_sub z]
      exact_mod_cast min_le_left _ _
    rw [show (m - (A:ℝ)/800) / (D/800) = (800*m-A)/D by ring]
    exact div_le_div_of_nonneg_right (l.trans h) hD.le

theorem inner_bound {A D p q : ℕ} {m : ℝ} (hp : 0 < D)
    (h : (p:ℝ)-q ≤ 800*m-A) :
    inner (A/800) (D/800) m ≤ (U D p q : ℝ)/(2*D) := by
  have hc := cut_le hp h
  have hD : (0:ℝ) < D := by exact_mod_cast hp
  have h1 : cut D p q ≤ 2*D := by rw [cut_eq]; omega
  unfold inner
  change _ ≤ ((2*D-cut D p q:ℕ):ℝ)/(2*D)
  rw [Nat.cast_sub h1]
  push_cast
  field_simp at hc ⊢
  linarith

theorem outer_bound {A D p q : ℕ} {m : ℝ} (hp : 0 < D)
    (h : (p:ℝ)-q ≤ 800*(-m)-A) :
    outer (A/800) (D/800) m ≤ (V D p q : ℝ)/(2*D) := by
  have hc := cut_le hp h
  have hD : (0:ℝ) < D := by exact_mod_cast hp
  have h1 : cut D p q ≤ D := by rw [cut_eq]; omega
  unfold outer
  change _ ≤ ((D-cut D p q:ℕ):ℝ)/(2*D)
  rw [Nat.cast_sub h1]
  field_simp at hc ⊢
  linarith

def bill (c d e f u v i o : ℕ) : ℕ :=
  Nat.add (Nat.add c (Nat.mul d (Nat.add i o)))
    (Nat.add (Nat.mul (Nat.mul u u) (Nat.add e (Nat.mul f i)))
      (Nat.mul (Nat.mul v v) (Nat.add e (Nat.mul f o))))

def tax (c d e f u v i o : ℕ) : ℕ := Pack.cost (bill c d e f u v i o) 0 0

/-- Four integer coefficients shared by all cells on one side at one scale. -/
structure Paid (K0 K1 γ fee base : ℝ) (D c d e f : ℕ) : Prop where
  fee0 : 0 ≤ fee
  a0 : base + fee * loss γ (D/800) * (2*K0) ≤ c/2^37
  a1 : fee * loss γ (D/800) * K1 ≤ d/2^37
  b0 : fee * K0 / (2*D)^2 ≤ e/2^37
  b1 : fee * K1 / (2*D)^2 ≤ f/2^37

theorem tax_le {K0 K1 γ fee base m : ℝ} {A D c d e f u v i o : ℕ}
    (k0 : 0 ≤ K0) (k1 : 0 ≤ K1)
    (p : Paid K0 K1 γ fee base D c d e f)
    (hu : inner (A/800) (D/800) m ≤ (u:ℝ)/(2*D))
    (hv : outer (A/800) (D/800) m ≤ (v:ℝ)/(2*D)) :
    base + fee * price γ (A/800) (D/800) m (K0+K1*i) (K0+K1*o) ≤
      (tax c d e f u v i o : ℝ)/131072 := by
  have r := Pack.cost_ge (bill c d e f u v i o) 0 0
  simp only [Nat.cast_zero, zero_mul, add_zero] at r
  refine le_trans ?_ r
  have eq : bill c d e f u v i o = c+d*(i+o)+(u*u*(e+f*i)+v*v*(e+f*o)) := rfl
  rw [eq, price]
  push_cast
  have h := pow_le_pow_left₀ (le_trans (by norm_num) (irange _ _ _).1) hu 2
  have g := pow_le_pow_left₀ (orange _ _ _).1 hv 2
  rw [div_pow] at h g
  have l := p.fee0
  have m1 := mul_le_mul_of_nonneg_right h (show 0 ≤ fee*(K0+K1*i) by positivity)
  have m2 := mul_le_mul_of_nonneg_right g (show 0 ≤ fee*(K0+K1*o) by positivity)
  linear_combination m1 + m2 + p.a0 + ((i:ℝ)+o) * p.a1 +
    ((u:ℝ)^2+(v:ℝ)^2) * p.b0 + ((u:ℝ)^2*i+(v:ℝ)^2*o) * p.b1

end
end Theory.KitaevCut.Zone
