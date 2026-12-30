import ProductEdges

/-!
# A sufficient test on unrestricted words
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products
open _root_.Theory.KitaevCut.Localization Filter Matrix Join Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

def move (n : ℕ) (b : Bool) : IMat n := if b then right n else left n

def word (n : ℕ) (w : List Bool) : Vec n :=
  w.foldr (fun b v => move n b *ᵥ v) (Pi.single (vac n) 1)

def Words (n : ℕ) : Prop :=
  ∀ x y : List Bool, 0 ≤ word n x ⬝ᵥ (gap n *ᵥ word n y)

theorem test_row (n m i : ℕ) (f : Vec n → ℤ)
    (add : ∀ x y, f (x+y) = f x + f y)
    (good : ∀ w : List Bool, w.length = m → 0 ≤ f (word n w)) :
    0 ≤ f (row n m i) := by
  induction m generalizing f i with
  | zero =>
    rw [row_zero]
    split
    · exact good [] rfl
    · have h := add 0 0
      rw [zero_add] at h
      omega
  | succ m ih =>
    rw [row_next,add]
    apply add_nonneg
    · apply ih i (fun v => f (left n *ᵥ v))
      · intro x y
        rw [mulVec_add,add]
      · intro w hw
        exact good (false :: w) (by simp [hw])
    split
    · have h := add 0 0
      rw [zero_add] at h
      omega
    · apply ih (i-1) (fun v => f (right n *ᵥ v))
      · intro x y
        rw [mulVec_add,add]
      · intro w hw
        exact good (true :: w) (by simp [hw])

theorem test_entry (n m k i j : ℕ)
    (ok : ∀ x y : List Bool, x.length = m → y.length = k →
      0 ≤ word n x ⬝ᵥ (gap n *ᵥ word n y)) : 0 ≤ entry n m k i j := by
  apply test_row n m i (fun v => v ⬝ᵥ (gap n *ᵥ row n k j)) (fun x y => add_dotProduct x y _)
  intro x hx
  apply test_row n k j (fun v => word n x ⬝ᵥ (gap n *ᵥ v))
  · intro y z
    rw [mulVec_add,dotProduct_add]
  · exact fun y hy => ok x y hx hy

theorem profile_of_words (h : Words n) : Profile n :=
  fun m k i j _ _ => test_entry n m k i j fun x y _ _ => h x y

theorem single_of_words (hp : IsLeast {a : ℝ | a ∈ Icc 0 (1/2 : ℝ) ∧ densityE a = 0} p)
    (ok : ∀ N : ℕ, ∃ n ≥ N, Words n) :
    ∀ α ∈ Icc p (1/2 : ℝ), densityE α = 0 := by
  apply single_of_profiles hp
  intro N
  obtain ⟨n,hn,h⟩ := ok N
  exact ⟨n,hn,profile_of_words h⟩

end
end Theory.KitaevCut.Products
