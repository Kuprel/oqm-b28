import SweepWindow
import Kitaev.Cut.RawW

/-! Interpret the integer tests for a skew end operator. -/
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Cert
open Finset Block Window
section
variable {d h wt s w su T : ℕ} {Rc Lc Uc RR LL E1 E2 : Code} (t : Ten d (h+1) wt s w su T Rc Lc Uc) (r : Rows d (h+1) wt s w su Rc Lc Uc RR LL E1 E2)
variable (u sP B : ℕ) (A : Code) {x y : ℕ}

theorem sq_eq (l : ℕ) (Λ : Mat) (hx : x < 2^(l+1)) (hy : y < 2^(l+1)) :
    Field.sq l Λ x y = rgt l (fun i j => ∑ z ∈ range (2^l), Λ z i * Λ z j) x y := by
  have h1 : ∀ x, x < 2^(l+1) → x/2^l < 2^1 := fun x hx => by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact hx
  rw [Field.sq, split_pow, sum_comm, sum_eq_single (x/2^l)]
  · rw [rgt]
    by_cases c : x/2^l = y/2^l
    · rw [ite_eq_left c]
      refine sum_congr rfl fun z hz => ?_
      have hz := mem_range.1 hz
      rw [rgt, rgt, (low_div hz).1, (low_div hz).2, ite_eq_left rfl, ite_eq_left c]
    · rw [ite_eq_right c]
      refine sum_eq_zero fun z hz => ?_
      rw [rgt, rgt, (low_div (mem_range.1 hz)).2, ite_eq_right c, mul_zero]
  · intro b _ hb
    refine sum_eq_zero fun z hz => ?_
    rw [rgt, (low_div (mem_range.1 hz)).2, ite_eq_right hb, zero_mul]
  · intro hn; exact absurd (mem_range.2 (h1 x hx)) hn

/-- The square is stored once for all columns. -/
theorem sq_sem (l : ℕ) {uy sy uΛ sΛ : ℕ} {Y Λ : Code} (hY : ∀ i < 2^l, ∀ j < 2^l, iM uy sy Y i j = ∑ z ∈ range (2^l), iM uΛ sΛ Λ z i * iM uΛ sΛ Λ z j)
    (hx : x < 2^(l+1)) (hy : y < 2^(l+1)) (c : ℤ) :
    ((th c (2^l) uy sy Y).sem w x y : ℝ) = c * (2^B*2^B) * Field.sq l (mk uΛ sΛ B Λ) x y := by
  have p : 0 < 2^l := by positivity
  rw [th_sem p, sq_eq l _ hx hy, rgt]
  by_cases q : x/2^l = y/2^l
  · rw [ite_eq_left q, ite_eq_left q]
    have e : (en uy sy (Y (x%2^l)) (y%2^l) : ℝ) = ∑ z ∈ range (2^l), (iM uΛ sΛ Λ z (x%2^l) : ℝ) * (iM uΛ sΛ Λ z (y%2^l) : ℝ) := by
      have := congrArg (Int.cast : ℤ → ℝ) (hY _ (Nat.mod_lt x p) _ (Nat.mod_lt y p))
      push_cast at this; exact this
    rw [Int.cast_mul, e, mul_assoc]
    congr 1
    rw [mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [mk]
    field_simp
  · rw [ite_eq_right q, ite_eq_right q]; simp

def comm (h u s : ℕ) (A : Code) (x y : ℕ) : ℤ :=
  let z := x ^^^ (1 <<< (h+1))
  if z/2^(h+1) = y/2^(h+1) then
    (sg (z%2^(h+1)) h - sg (y%2^(h+1)) h) * iM u s A (z%2^(h+1)) (y%2^(h+1))
  else 0

theorem comm_sem {l u s B : ℕ} {K F : Code}
    (hF : ∀ i < 2^(l+2), ∀ j < 2^(l+2), 2 * iM 53 52 F i j = comm l u s K i j)
    (hx : x < 2^(l+2)) (hy : y < 2^(l+2)) (c : ℤ) :
    ((th c (2^(l+2)) 53 52 F).sem w x y : ℝ) = c * 2^B *
      (Field.lin (l+1) (Field.jump (fun z => sgnb z l) (mk u s B K)) x y / 2) := by
  rw [rgt_sem 53 52 B F, rgt, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy,
    ite_eq_left rfl, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  have h := congrArg (Int.cast : ℤ → ℝ) (hF x hx y hy)
  simp only [Field.lin, Field.jump, rgt, mk, comm] at *
  split_ifs at h ⊢
  · push_cast at h
    simp only [sg_eq] at h
    rw [show (iM 53 52 F x y:ℝ) = _ / 2 from (eq_div_iff (by norm_num)).mpr ((mul_comm _ _).trans h)]
    ring
  · push_cast at h
    rw [show (iM 53 52 F x y:ℝ) = 0 by linarith]
    ring

/-- A window: `c1 bond + cJ ΛJ + cY Λ² + cδ + cS S - …`. -/
def sweepT (d h su uS sS uΛ sΛ uY sY uP sP m : ℕ) (gn gd c1 cJ cY cδ cS cμ cν cP : ℤ) (E1 E2 S S' Λ F Y P R : Code) : List Tm :=
  bdD c1 gn gd m h :: bdF c1 gn gd m h :: th cJ (2^(h+2)) 53 52 F :: th cY (2^(h+1)) uY sY Y :: idT cδ :: tl cS (2^(h+1)) uS sS S ::
    th cμ (2^(h+1)) uS sS S :: th cν (2^(h+1)) uS sS S' :: [.cj cP (2*d) uP sP P su E1, .cj cP (2*d) uP sP R su E2]

include r in
theorem sweepT_sem {uS sS uΛ sΛ uY sY uP sP m B : ℕ} {gn gd c1 cJ cY cδ cS cμ cν cP : ℤ} {S S' Λ F Y P R : Code} {g D β γ δ μ ν : ℝ}
    (hF : ∀ i < 2^(h+2), ∀ j < 2^(h+2), 2 * iM 53 52 F i j = comm h uΛ sΛ Λ i j)
    (hY : ∀ i < 2^(h+1), ∀ j < 2^(h+1), iM uY sY Y i j = ∑ z ∈ range (2^(h+1)), iM uΛ sΛ Λ z i * iM uΛ sΛ Λ z j)
    (hg : (gn:ℝ) = g*gd) (h1 : (c1:ℝ)*gd^2 = D*β) (hJ : (cJ:ℝ)*2^B = D*(2*γ)) (hY' : (cY:ℝ)*(2^B*2^B) = -(D*γ)) (hδ : (cδ:ℝ) = D*δ)
    (hS : (cS:ℝ)*2^B = D) (hμ : (cμ:ℝ)*2^B = -(D*μ)) (hν : (cν:ℝ)*2^B = -(D*ν)) (hP : (cP:ℝ)*(2^B*(2^(T*(h+1))*2^(T*(h+1)))) = -D)
    {x y : ℕ} (hx : x < 2^(h+2)) (hy : y < 2^(h+2)) :
    (semT w x y (sweepT d h su uS sS uΛ sΛ uY sY uP sP m gn gd c1 cJ cY cδ cS cμ cν cP E1 E2 S S' Λ F Y P R) : ℝ) = D * (β * bond g h x y +
      γ * Field.reward h (mk uΛ sΛ B Λ) x y + δ * one x y + lft (mk uS sS B S) x y - μ * rgt (h+1) (mk uS sS B S) x y -
      ν * rgt (h+1) (mk uS sS B S') x y - (fam t).PL (mk uP sP B P) 0 x y - (fam t).QR (mk uP sP B R) 0 x y) := by
  have hy' : y < 2*2^(h+1) := by rw [← pow_succ']; exact hy
  simp only [sweepT, semT]
  push_cast
  rw [← add_assoc, bd_sem hg, comm_sem (B := B) hF hx hy, sq_sem (B := B) (h+1) hY hx hy, id_sem', lft_sem uS sS B S hy', rgt_sem uS sS B S, rgt_sem uS sS B S',
    PL_sem t r uP sP B P hx hy, QR_sem t r uP sP B R hx hy, h1, hJ, hY', hδ, hS, hμ, hν, hP]
  unfold Field.reward
  ring

end
end Theory.KitaevCut.Cert
