"""Specializations of the existing cut proofs for the count-dependent estimate."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
CUT = HERE.parents[1] / "Kitaev" / "Cut"


def change(src, old, new, count=1):
    if src.count(old) != count:
        raise ValueError(f"expected {count} copies of {old!r}")
    return src.replace(old, new)


def base():
    """Only the second envelope inequality needs to be tested at realizable contents."""
    src = (CUT / "Base.lean").read_text()
    start = src.index("namespace Form")
    head = "import Kitaev.Cut.Base\n\n" + src[src.index("set_option"):src.index("/-- Distinct")]
    head += src[start:src.index("/-- An envelope")]
    src = head + src[src.index("/-- **The base"):]
    src = change(src, "theorem base ", "theorem base_count ")
    src = change(src, "∀ y : ℝ, 1 ≤ y*n → y ≤ 1 → s y ^ 2 ≤ (m₂ * g i₂ y)^2 * (y*n)",
                 "∀ x : X, 1 ≤ a x*n → a x ≤ 1 → s (a x) ^ 2 ≤ (m₂ * g i₂ (a x))^2 * (a x*n)")
    return change(src, "e2 (a x) (ge1 x h)", "e2 x (ge1 x h)")


def pairs(cfg):
    """Use the existing cut and boundary arguments with the new estimate inside a block."""
    src = (CUT / "BaseTab.lean").read_text()
    prefix = """import CountCore
import CountHeld
import CountRows

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Count
open Finset hiding val ext
open Window Pack
noncomputable section

section
variable {s B M : ℕ} {e w₁ : ℝ} {he : 0 < e} {S : Spec}
  (HW : HeldW e S.E w₁ S.w S.d) (HN : HeldN e he)

include HW HN in
theorem pairs (hE : 0 ≤ (S.E:ℝ)) (hd : 0 ≤ (S.d:ℝ))
    (hν : S.ν = nuq) (hδ : S.δ = dnu) (hC : S.C = CQ) (hc : S.c = cQ)
    (hs : 35 ≤ s) (hs' : s ≤ 881) (hB : 1 ≤ B) (hM : s+847*B+16 = M)
    {VC U A T : Code} {v1 v3 : ℕ}
    (hv1 : (S.E:ℝ)/200 ≤ (v1:ℝ)/2^40)
    (hv3 : (v3:ℝ)/2^40 ≤ (S.E:ℝ)*(199/200) - w₁)
    (hr : ∀ i < 801, S.rowOK U A T i = true)
    (ht : ∀ i < 801, ∀ q < 200, Spec.cellOK VC A T i q = true)
"""
    boundary = src[src.index("    (h00 : dig"):src.index("    have rr :=")]
    boundary = boundary.replace("fun x => E*","fun x => (S.E:ℝ)*")
    setup = """    have pr := Spec.profile hr
    have C0 := CQ0
    have mu0 := S.P.hm
"""
    apply = src[src.index("    have base := (chain"):src.index("      (s := P.s)")]
    apply = change(apply, ").base (n := 800)", ").base_count (n := 800)")
    apply = apply.replace("fun x => E*", "fun x => (S.E:ℝ)*").replace(" - w₂", " - S.w")
    apply = change(apply, "d0", "S.d", 2)
    body = """      (s := S.P.s) (c := S.P.c) (fun y => Ramp0.circ _ _) S.P.s0 S.P.s00
      S.P.f 0 (Profile.g (ur U) S.L) 0 (L₁ := 2*S.P.l^2) (L₂ := 4*(S.L:ℝ)^2)
      (m₁ := 2*S.P.l) (m₂ := √S.P.mu)
      (by positivity) (by positivity) (mul_nonneg (by norm_num) S.P.hl)
      (Real.sqrt_nonneg _) S.P.f_nn (Profile.g0 _ _) S.P.f1 (Profile.g1 _ _)
      S.P.f2 pr.g2 (fun y z _ _ => S.P.e1 y z) (fun x _ _ => by
        obtain ⟨i,hi,eq⟩ := count_exists (s := s) hb x
        rw [eq]
        exact Spec.covers hr hi) (ψ := ψ) hψ
    set G := (S.factor:ℝ) with hG
    have defG := S.factor_eq
    rw [hC] at defG
    have G1 : 1 ≤ G := by
      rw [hG, defG, add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    rw [← defG] at base
    have pt : ∀ x : Fin (2^M), val (dig (VC (cell 200 (blk s B ((b:ℤ)+1) x))) (cell 200 (blk s B b x))) * G ≤
        S.P.s (blk s B b x)^2 * ((S.E:ℝ)*(1 - blk s B ((b+1 : ℕ):ℤ) x) - S.w -
          S.d*(((800:ℕ):ℝ) - (blk s B b x*((800:ℕ):ℝ)+1)/2)) -
        (800*((nuq:ℝ) + dnu*blk s B b x) + cQ) *
          (13/((800:ℕ):ℝ)^2*(2*S.P.l*S.P.f 0 (blk s B b x))^2 +
          (√S.P.mu*Profile.g (ur U) S.L 0 (blk s B b x))^2 +
          13/((800:ℕ):ℝ)^2*(13/((800:ℕ):ℝ)^2*(CQ:ℝ)*(2*S.P.l)^2*(2*S.P.l^2) +
            (CQ:ℝ)*(√S.P.mu)^2*(4*(S.L:ℝ)^2))) := by
      intro x
      obtain ⟨i,hi,eq⟩ := count_exists (s := s) hb x
      have right := (blk_mem (s := s) (B := B) ((b:ℤ)+1) x).2
      have v := Spec.bound hr ht hE (by change 0 ≤ G; linarith) hi right
      rw [Spec.loss_eq pr hi, hν, hδ, hc, hC] at v
      rw [eq, show ((b+1 : ℕ):ℤ) = (b:ℤ)+1 by push_cast; rfl,
        show (i:ℝ)/800*((800:ℕ):ℝ) = i by push_cast; ring]
      push_cast at v ⊢
      exact v
"""
    end = src[src.index("    have sum := sum_le_sum"):]
    end = change(end, "end Theory.KitaevCut.BaseTab", "end Theory.KitaevCut.Count")
    prefix = prefix.replace("CountHeld", cfg.NAME+"Held").replace("Theory.KitaevCut.Count", cfg.SPACE)
    end = end.replace("Theory.KitaevCut.Count", cfg.SPACE)
    return (prefix + boundary + setup + apply + body + end).replace("if_pos", "ite_eq_left").replace("if_neg", "ite_eq_right")


# Sixteen separate kernel computations avoid a single giant proof term.
PARTS = [(50*k, 50 + int(k == 15)) for k in range(16)]


def spec(cfg):
    body = f"""import {cfg.NAME}Range
import CountRows

set_option autoImplicit false
namespace {cfg.SPACE}.Tables
open Pack

def cfg : Spec where
  l := {cfg.SLOPE}
  shift := {cfg.ORIGIN/cfg.SLOPE}
  high := {cfg.HIGH}
  mu := {cfg.RATE}
  L := {cfg.LIP}
  E := E₀
  w := w₂
  d := d₀
  ν := nuq
  δ := dnu
  c := cQ
  C := CQ
  hl := by norm_num
  hs := by norm_num
  hh := by norm_num
  hm := by norm_num
  top := by norm_num

theorem all_counts {{P : ℕ → Prop}}
"""
    for j, (off, size) in enumerate(PARTS):
        body += f"    (h{j} : ∀ p < {size}, P ({off}+p))\n"
    body += """    : ∀ k < 801, P k := by
  intro k hk
  have take : ∀ a n : ℕ, (∀ p < n, P (a+p)) → a ≤ k → k < a+n → P k := by
    intro a n h lo hi
    have : P (a+(k-a)) := h (k-a) (by omega)
    rwa [Nat.add_sub_cancel' lo] at this
"""
    for j, (off, size) in enumerate(PARTS):
        step = f"exact take {off} {size} h{j} (by omega) (by omega)\n"
        body += f"  rcases Nat.lt_or_ge k {off+size} with c | c\n  · " + step if j < 15 else "  " + step
    return body + f"\nend {cfg.SPACE}.Tables\n"
