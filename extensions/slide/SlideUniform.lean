import SlideRatio

/-!
# Uniform control at all insertion positions and at the center
-/

set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Theory.KitaevCut.Slide
open Matrix Finset Set Filter KitaevLimit Join Theory.KitaevCut.Localization Turn Prefix Walsh
open scoped Topology
noncomputable section

variable {m n i j k N : ℕ} {a b r s t c p q K h z : ℝ}

variable {u : Vec n} {v : Vec (n+1)}

theorem rel_interval (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0)
    (hz : z ≤ (r-|r-t| * ((n:ℝ)+1))/2) :
    z + mass i u v ≤ rel i u v ∧
    (1+rel i u v)*(1+z+mass (n-i) u v) ≤ 2 := by
  constructor
  · linarith only [hz,(abs_le.mp (balance hi ht hr hu hv)).2]
  · rw [← reflect_rel hi ht hr hu hv]
    apply mul_le_mul_of_nonneg_left _ (by linarith only [rel_pos hi ht hr hu hv])
    linarith only [hz,(abs_le.mp (balance (Nat.sub_le n i) ht hr hu hv)).2]

theorem rel_upper (hi : i ≤ n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0)
    (hz₀ : 0 ≤ z) (hz : z ≤ (r-|r-t| * ((n:ℝ)+1))/2) :
    rel i u v ≤ (1-z)/(1+z) := by
  rw [le_div_iff₀ (by positivity)]
  have h := (rel_interval hi ht hr hu hv hz).2
  have h' := (mul_nonneg (rel_pos hi ht hr hu hv).le
    (mass_nonneg (Nat.sub_le n i) ht hr hu hv))
  linarith only [h,h',mass_nonneg (Nat.sub_le n i) ht hr hu hv]

theorem center_bound (hi : i+i = n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0) :
    |mass i u v - (Real.sqrt 2 - 1 - r/2)| ≤ |r-t| * ((n:ℝ)+1)/2 := by
  have hh := balance (i := i) (by omega) ht hr hu hv
  rw [center_rel hi ht hr hu hv] at hh
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂]

def uniform (r : ℝ) (u : Vec n) (v : Vec (n+1)) (z : ℝ) : Prop :=
  ∀ i ≤ n, |rel i u v - mass i u v - r/2| < z*r

theorem severe_uniform (hz : 0 < z) (ht : 0 < t) (htr : t < r)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0)
    (h : severe n (1/(2*z)) t r u v) :
    uniform r u v z := by
  intro i hi
  have h₀ := h.1
  rw [one_div,inv_mul_eq_div,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at h₀
  have hb := balance hi ht (ht.trans htr) hu hv
  rw [abs_of_pos (sub_pos.mpr htr)] at hb
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  apply abs_lt.mpr
  constructor <;> linarith only [h₁,h₂,h₀]

theorem center_uniform (hi : i+i = n) (ht : 0 < t) (hr : 0 < r)
    (hu : Good (D t n) u 0) (hv : Good (D r (n+1)) v 0)
    (h : uniform r u v z) :
    |mass i u v - (Real.sqrt 2 - 1 - r/2)| < z*r := by
  have hh := h i (by omega)
  rw [center_rel hi ht hr hu hv] at hh
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hh
  apply abs_lt.mpr
  constructor <;> linarith only [h₁,h₂]

end
end Theory.KitaevCut.Slide
