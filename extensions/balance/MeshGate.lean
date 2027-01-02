import MeshCharge
import MeshGrid
import ZoneTable

set_option autoImplicit false
namespace Theory.KitaevCut.Zone.Mesh
open Pack

def sideR (one high T S W A D c d e f : ℕ) (VC WC : Code) (p s : ℕ) : Bool :=
  let a := zright S A D c d e f p s
  cond (Nat.ble a 131071)
    (cellpair one high WC (VC p) (dig (VC s) p) a
      (down W (zRlo T S W p s)) (up W (zRhi T S W p s)) p s) false

def sideL (one high T S W A D c d e f : ℕ) (VC WR VR : Code) (p s : ℕ) : Bool :=
  let a := zleft S A D c d e f p s
  cond (Nat.ble a 131071)
    (cellpair one high VR (WR s) (dig (VC s) p) a
      (down W (zLlo T S W p s)) (up W (zLhi T S W p s)) p s) false

noncomputable section
def q (w : ℕ) : ℝ := 0.6226 / ((w:ℝ)/3200)^2
def extra (γ : ℝ) (D W : ℕ) : ℝ := q W * rate γ (D/3200)

theorem extra0 {γ : ℝ} (h : 0 ≤ γ) (D W : ℕ) : 0 ≤ extra γ D W := by
  unfold extra q rate loss
  positivity

variable {X K : Type} [Fintype X] [Fintype K] (F : Form X K)
variable {γ K0 K1 : ℝ} {A D T S W c d e f WR : ℕ} {x y : X → ℝ}

theorem on_right {T₀ : ℝ} (ht : 0 < T₀) (pos : ∀ ψ, 0 ≤ F.E ψ) (hγ : 0 ≤ γ) (k0 : 0 ≤ K0) (k1 : 0 ≤ K1)
    (hw : 0 < W) (hd : 0 < D) (hxy : ∀ k z, y z = y (F.σ k z) ∨ x z = x (F.σ k z))
    (hx : ∀ z, 0 ≤ x z ∧ x z ≤ 1) (hy : ∀ z, 0 ≤ y z ∧ y z ≤ 1)
    (dx : ∀ k z, |x z-x (F.σ k z)| ≤ 2*(A/3200 : ℝ)) (dy : ∀ k z, |y z-y (F.σ k z)| ≤ 2*(A/3200 : ℝ))
    (nx : F.Noise (F.var x) (fun z => K0 + K1 * cell 800 (x z)) γ)
    (ny : F.Noise (F.var y) (fun z => K0 + K1 * cell 800 (y z)) γ)
    (pay : Paid K0 K1 γ (T₀*q W) 0 D c d e f) :
    F.Noise (F.chd (fun z => sn (clip (Tail.crd (y z-((S:ℝ)-T)/1600) (x z-T/1600) / (W/3200))))
      (fun z => cs (clip (Tail.crd (y z-((S:ℝ)-T)/1600) (x z-T/1600) / (W/3200)))))
      (fun z => (zright S A D c d e f (cell 800 (x z)) (cell 800 (y z)):ℝ)/131072/T₀) (extra γ D W) := by
  have var_eq : ∀ a : X → ℝ, ∀ t : ℝ, F.var (fun z => a z - t) = F.var a := by
    intro a t; ext; simp only [Form.var]; ring
  refine enlarge F (decide_noise F (A := A/3200) (D := D/3200) (w := W/3200)
    (o := fun z => y z-((S:ℝ)-T)/1600) (i := fun z => x z-T/1600) pos hγ (by positivity) (by positivity)
    (fun k z => ?_) (fun k z => ?_) (by rw [var_eq]; exact ny) (by rw [var_eq]; exact nx)) ?_
  · exact (hxy k z).imp (fun h => by rw [h]) fun h => by rw [h]
  · convert mean_bound (hxy k z) (dy k z) (dx k z) using 2
    ring
  · intro z
    apply (le_div_iff₀ ht).mpr
    have p := right_price (A := A) k0 k1 hd pay (hx z) (hy z) S T
    unfold q at p
    linarith only [p]

theorem on_left {T₀ : ℝ} (ht : 0 < T₀) (pos : ∀ ψ, 0 ≤ F.E ψ) (hγ : 0 ≤ γ) (k0 : 0 ≤ K0) (k1 : 0 ≤ K1)
    (hw : 0 < W) (hd : 0 < D) (hxy : ∀ k z, x z = x (F.σ k z) ∨ y z = y (F.σ k z))
    (hx : ∀ z, 0 ≤ x z ∧ x z ≤ 1) (hy : ∀ z, 0 ≤ y z ∧ y z ≤ 1)
    (dx : ∀ k z, |x z-x (F.σ k z)| ≤ 2*(A/3200 : ℝ)) (dy : ∀ k z, |y z-y (F.σ k z)| ≤ 2*(A/3200 : ℝ))
    (nx : F.Noise (F.var x) (fun z => K0 + K1 * cell 800 (x z)) γ)
    (ny : F.Noise (F.var y) (fun z => K0 + K1 * cell 800 (y z)) γ)
    (pay : Paid K0 K1 γ (T₀*(1+extra γ D WR)*q W) 0 D c d e f) :
    F.Noise (F.chd (fun z => sn (clip (Tail.crd (((S:ℝ)-T)/1600-x z) (T/1600-y z) / (W/3200))))
      (fun z => cs (clip (Tail.crd (((S:ℝ)-T)/1600-x z) (T/1600-y z) / (W/3200)))))
      (fun z => ((zleft S A D c d e f (cell 800 (x z)) (cell 800 (y z)):ℝ)/131072) / (T₀*(1+extra γ D WR))) (extra γ D W) := by
  have var_eq : ∀ a : X → ℝ, ∀ t : ℝ, F.var (fun z => t - a z) = F.var a := by
    intro a t; ext; simp only [Form.var]; ring
  refine enlarge F (decide_noise F (A := A/3200) (D := D/3200) (w := W/3200)
    (o := fun z => ((S:ℝ)-T)/1600-x z) (i := fun z => T/1600-y z) pos hγ (by positivity) (by positivity)
    (fun k z => ?_) (fun k z => ?_) (by rw [var_eq]; exact nx) (by rw [var_eq]; exact ny)) ?_
  · exact (hxy k z).imp (fun h => by rw [h]) fun h => by rw [h]
  · have h := mean_bound (hxy k z) (dx k z) (dy k z)
    rw [← abs_neg]
    convert h using 2
    ring
  · intro z
    have r := extra0 hγ D WR
    apply (le_div_iff₀ (by positivity)).mpr
    have p := left_price (A := A) k0 k1 hd pay (hx z) (hy z) S T
    unfold q at p
    linarith only [p]

end
end Theory.KitaevCut.Zone.Mesh
