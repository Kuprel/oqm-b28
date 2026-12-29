import FrontRange
import CreditTouch
import LiftRange
import RawWide

/-! A single rational certificate suffices for the bound on the first zero. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Theory.KitaevCut.Count.Lift
open Cert

def _root_.Theory.KitaevCut.Cert.RawWide.liftNum (r : RawWide) : NumW :=
  ⟨(r.u:ℚ)/(4*r.q), r.E/2^44, r.d0/2^44, r.c/2^44, r.c'/2^44, fun s => r.dr s/2^44⟩

theorem NodeW.wide {r : RawWide} (G : r.Good) (h : r.K ≤ 64) : NodeW r.liftNum := by
  have e1 : ((r.liftNum.e : ℚ):ℝ) = r.ε := by simp only [RawWide.liftNum, RawWide.ε]; push_cast; rfl
  have e2 : ((r.liftNum.E : ℚ):ℝ) = r.E/2^44 := by simp only [RawWide.liftNum]; push_cast; rfl
  have e3 : ((r.liftNum.d : ℚ):ℝ) = r.d0/2^44 := by simp only [RawWide.liftNum]; push_cast; rfl
  have e4 : ((r.liftNum.c : ℚ):ℝ) = r.c/2^44 := by simp only [RawWide.liftNum]; push_cast; rfl
  have e5 : ((r.liftNum.q : ℚ):ℝ) = r.c'/2^44 := by simp only [RawWide.liftNum]; push_cast; rfl
  have e6 : (fun s => ((r.liftNum.dr s : ℚ):ℝ)) = fun s => (r.dr s:ℝ)/2^44 := by funext s; simp only [RawWide.liftNum]; push_cast; rfl
  rw [NodeW, e1, e2, e3, e4, e5, e6]
  exact ⟨(RawWide.small G).ramp.pad G.K5 h, ⟨(RawWide.small G).hardC.pad G.K5 h⟩⟩

end Theory.KitaevCut.Count.Lift

namespace Theory.KitaevCut.Count.Front
open Cert Window Finset

variable {e : ℝ}

def EnergyOK (n : Lift.NumW) (e : ℚ) : Prop :=
  n.e = e ∧ 0 < e ∧ 0 ≤ n.E ∧ 0 ≤ n.d ∧
  n.E = E₀ ∧ n.d = d₀ ∧ n.w+934*n.d = w₁ ∧ n.w+65*n.d-13*e^2 = w₂ ∧
  n.E + 5*n.d ≤ n.w - n.q ∧ 1/7000 ≤ -n.q - 1000*n.d

instance (n : Lift.NumW) (e : ℚ) : Decidable (EnergyOK n e) := by unfold EnergyOK; infer_instance

theorem from_energy {n : Lift.NumW} {a : ℚ} (node : Lift.NodeW n) (ok : EnergyOK n a)
    (ha : (a:ℝ) = e) : HeldW e E₀ w₁ w₂ d₀ := by
  obtain ⟨eq,pos,ne,nd,ee,dd,w1,w2,allow,short⟩ := ok
  rw [← ha, ← eq]
  rw [← eq] at pos w2
  obtain ⟨C,⟨X⟩⟩ := node
  have E : 0 ≤ (n.E:ℝ) := by exact_mod_cast ne
  have d : 0 ≤ (n.d:ℝ) := by exact_mod_cast nd
  have w : ww (n.c:ℝ) n.d (fun s => (n.dr s:ℝ)) = n.w := by
    simp only [ww, Lift.NumW.w]
    push_cast
    ring
  rw [← ee, ← dd, ← w1, ← w2]
  refine HeldW.of C X (by decide) le_rfl (by exact_mod_cast pos) E d ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (try rw [w]); push_cast
  all_goals first | linarith only | exact_mod_cast allow | (have h := (Rat.cast_le (K := ℝ)).mpr short; push_cast at h; exact h)

def Extra (e : ℝ) (he : 0 < e) : Prop :=
  ∀ {s B M : ℕ}, 4 ≤ s → s+871*B+16 = M → ∀ {b : ℕ}, b < B →
    (chain (1+e) (by linarith) M).Noise
      (fun k x => ∑ i : Fin 800, |emp (s+871*b+i) 12 x - emp (s+871*b+i) 12 ((chain (1+e) (by linarith) M).σ k x : ℕ)|)
      (fun x => 800*((nuq₁:ℝ) + dnu₁*blkD s B b x) + cQ₁ +
        ∑ i : Fin 800, credit e (s+871*b+i) x * emp (s+871*b+i) 12 x) CQ

def ExtraOK (r : RawN) (a : ℚ) : Prop :=
  (r.C:ℚ)/2^44 = CQ ∧ r.liftNum.e = a ∧ r.liftNum.n = nuq₁ ∧
  r.liftNum.m-5 = dnu₁ ∧ r.liftNum.c0+r.liftNum.c1+r.liftNum.c2+9*r.liftNum.n = cQ₁

instance (r : RawN) (a : ℚ) : Decidable (ExtraOK r a) := by unfold ExtraOK; infer_instance

theorem from_extra {r : RawN} {a : ℚ} (good : r.Good) (extra : r.Includes)
    (k : r.K ≤ 79) (ok : ExtraOK r a) (he : 0 < e) (ha : (a:ℝ) = e) : Extra e he := by
  obtain ⟨C,E,N,D,L⟩ := ok
  have er : r.ε = e := by rw [← ha, ← E]; unfold RawN.ε RawN.liftNum; push_cast; rfl
  have hC : (r.C:ℝ)/2^44 = CQ := by rw [← C]; push_cast; rfl
  have n : (r.νq:ℝ)/2^44 = nuq₁ := by rw [← N]; simp only [RawN.liftNum]; push_cast; rfl
  have d : (r.dν:ℝ)/2^44 - 5 = dnu₁ := by rw [← D]; simp only [RawN.liftNum]; push_cast; rfl
  have l : (r.νq:ℝ)/2^44 + r.c1/2^44 + r.c2/2^44 + 9*(r.νq/2^44) = cQ₁ := by
    rw [← L]; simp only [RawN.liftNum]; push_cast; rfl
  intro s B M hs hM b hb
  have h := credit_noise (RawN.small good).cert (RawN.strong good extra) k
    (by rwa [er]) (by rw [hC]; exact CQ0) hs hM hb
  clear ha
  subst e
  rw [hC, l, n, d] at h
  exact h

def NoiseOK (z : Lift.NumN) (a : ℚ) : Prop :=
  z.e = a ∧ z.n = nuq ∧ z.m = dnu ∧ z.c0+z.c1+z.c2+9*z.n ≤ cQ ∧ 0 ≤ z.c0+z.c1+z.c2

instance (z : Lift.NumN) (a : ℚ) : Decidable (NoiseOK z a) := by unfold NoiseOK; infer_instance

theorem from_noise {z : Lift.NumN} {a : ℚ} (node : Lift.NodeN z) (ok : NoiseOK z a)
    {he : 0 < e} (ha : (a:ℝ) = e) (extra : Extra e he) : HeldN e he := by
  obtain ⟨eq,nn,md,cc,pos⟩ := ok
  obtain ⟨N⟩ := node
  rw [eq, ha] at N
  exact HeldN.of N le_rfl he (by rw [nn]; exact nuq0) (by rw [md]; exact dnu0)
    (by exact_mod_cast pos) (by rw [nn]) (by rw [nn,md]) (by exact_mod_cast cc) extra

end Theory.KitaevCut.Count.Front
