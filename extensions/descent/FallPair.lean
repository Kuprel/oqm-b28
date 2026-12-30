import FallEnergy

/-!
# A short interval with strictly negative secant slope
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.KitaevCut.Descent
open Splice _root_.Theory.KitaevCut.Localization Filter Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n : ℕ} {e s t r : ℝ}
variable {a b x y z k p : ℝ}

theorem bisect (f : ℝ → ℝ) (h : x < y) (hd : 8*k*(y-x) ≤ f x - f y) (m : ℕ) :
    ∃ a b : ℝ, x ≤ a ∧ a < b ∧ b ≤ y ∧ 2^m*(b-a) ≤ y-x ∧
      8*k*(b-a) ≤ f a - f b := by
  induction m with
  | zero => exact ⟨x,y,le_rfl,h,le_rfl,by simp,hd⟩
  | succ m ih =>
    obtain ⟨a,b,ha,hab,hb,hlen,hdrop⟩ := ih
    let c := (a+b)/2
    by_cases hc : 8*k*(c-a) ≤ f a - f c
    · refine ⟨a,c,ha,by unfold c; linarith,by unfold c; linarith,?_,hc⟩
      rw [pow_succ]
      unfold c
      linarith only [hlen]
    · refine ⟨c,b,by unfold c; linarith,by unfold c; linarith,hb,?_,?_⟩
      · rw [pow_succ]
        unfold c
        linarith only [hlen]
      · linarith only [hc,hdrop]

theorem short_drop (f : ℝ → ℝ) (h : x < y) (hd : f y < f x) :
    ∃ k a b : ℝ, 0 < k ∧ x ≤ a ∧ a < b ∧ b ≤ y ∧ b-a ≤ k ∧
      8*k*(b-a) ≤ f a - f b := by
  let k := (f x - f y)/(8*(y-x))
  have hl := sub_pos.mpr h
  have hr := sub_pos.mpr hd
  have hk : 0 < k := by unfold k; positivity
  have he : 8*k*(y-x) = f x - f y := by unfold k; field_simp
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((y-x)/k) (by norm_num : (1:ℝ) < 2)
  obtain ⟨a,b,ha,hab,hb,hw,hd'⟩ := bisect f h he.le m
  exact ⟨k,a,b,hk,ha,hab,hb,
    le_of_mul_le_mul_left (hw.trans ((div_lt_iff₀ hk).mp hm).le) (by positivity),hd'⟩

theorem limit_interior
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0)
    (ht : 0 < t) (hle : t ≤ lastLimit) : limit t = 0 := by
  apply (limit_zero_iff ht).mpr
  apply h
  rw [first_zero_eq hp]
  exact ⟨one_div_le_one_div_of_le (by positivity) (by linarith),
    (div_le_iff₀ (by positivity : 0 < 2+t)).mpr (by linarith)⟩

theorem positive_interior
    (hp : IsLeast {α : ℝ | α ∈ Icc 0 (1/2 : ℝ) ∧ densityE α = 0} p)
    (h : ¬ ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0) :
    ∃ t ∈ Ioo rootLimit lastLimit, 0 < limit t := by
  obtain ⟨t,ht,hpos,_⟩ := third_root hp h
  have hh := rootLimit_mem.1.trans_lt ht.1
  have hn : limit t ≠ 0 := mt (limit_zero_iff hh).mp hpos.ne'
  exact ⟨t,ht,lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn)⟩

end
end Theory.KitaevCut.Descent
