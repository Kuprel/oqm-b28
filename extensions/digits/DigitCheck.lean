import DigitGram
import DigitBlend

/-!
# Integer evidence for disjoint intervals of rows
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Theory.KitaevCut.Products.Rays
open _root_.Theory.KitaevCut.Products Matrix Set KitaevLimit
open scoped Topology Real
noncomputable section

variable {m n k i j : ℕ} {a b r s t c d p : ℝ}

/-- A field gives an index and a natural coefficient. Only the resulting
list matters, as its weighted sum is checked exactly. -/
def readTerms [NeZero m] (len data : ℕ) : Terms m :=
  Nat.rec (motive := fun _ => Terms m) [] (fun j l =>
    ((data >>> (352*j+10)) &&& (2^342-1),
      Fin.ofNat m ((data >>> (352*j)) &&& 1023)) :: l) len

abbrev Evidence (m : ℕ) := Witness m × Witness m

def testRow (r : Fin m → Vec n) (u : Fin m → ℤ) (a b g : Vec n)
    (i : Fin m) (x : Evidence m) : Bool :=
  compact (r i) a u x.1 && compact (r i) b u x.2 &&
    checkSigns m (inner (r i) g)

def rowOK (r : Fin m → Vec n) (i : Fin m) : Prop :=
  represents r (left n *ᵥ r i) ∧ represents r (right n *ᵥ r i) ∧
    ∀ j, 0 ≤ r i ⬝ᵥ (gap n *ᵥ r j)

theorem testRow_true (h : Fintype.card (Cube n) ≤ 32) {U : Cube n → ℕ}
    (hu : every n (fun j => checkSmall m (U j)) = true) {a b g : Vec n}
    (ha : smallMat (left n) = true) (hb : smallMat (right n) = true)
    (hg : smallMat (gap n) = true)
    (ea : equal a (action (left n)ᵀ (place n)) = true)
    (eb : equal b (action (right n)ᵀ (place n)) = true)
    (eg : equal g (action (gap n) (joinRays m U)) = true)
    {u : Fin m → ℤ} (he : ∀ i, u i = code (unpackRays U i))
    (i : Fin m) (x : Evidence m) (e : testRow (unpackRays U) u a b g i x = true) :
    rowOK (unpackRays U) i := by
  simp only [testRow,Bool.and_eq_true] at e
  have hs := unpack_short hu
  exact ⟨compact_true h ha (hs i) hs ea he x.1 e.1.1,
    compact_true h hb (hs i) hs eb he x.2 e.1.2,gram_true h hu hg eg i e.2⟩

def batch [NeZero m] (t : Fin m → Evidence m → Bool) (a : ℕ) (l : List (Evidence m)) : Bool :=
  l.foldr (fun w rest j => t (Fin.ofNat m j) w && rest (j+1)) (fun _ => true) a

def Covers (r : Fin m → Vec n) (a b : ℕ) : Prop :=
  ∀ i : Fin m, a ≤ i.val → i.val < b → rowOK r i

theorem batch_true [NeZero m] {r : Fin m → Vec n} {t : Fin m → Evidence m → Bool}
    (ht : ∀ i w, t i w = true → rowOK r i) {a : ℕ} {l : List (Evidence m)}
    (h : batch t a l = true) : Covers r a (a+l.length) := by
  induction l generalizing a with
  | nil =>
    intro i hi hj
    simp only [List.length_nil] at hj
    omega
  | cons w l ih =>
    change (t (Fin.ofNat m a) w && batch t (a+1) l) = true at h
    rw [Bool.and_eq_true] at h
    intro i hi hj
    simp only [List.length_cons] at hj
    rcases hi.eq_or_lt with e | e
    · subst a
      have ei : Fin.ofNat m i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [ei] at h
      exact ht _ _ h.1
    · exact ih h.2 i (by omega) (by omega)

theorem Covers.join {r : Fin m → Vec n} {u v w : ℕ} (hu : Covers r u v) (hv : Covers r v w) :
    Covers r u w := by
  intro i hi hj
  rcases lt_or_ge i.val v with h|h
  · exact hu i hi h
  · exact hv i h hj

theorem certify_cover [NeZero m] {r : Fin m → Vec n}
    (h : equal (r 0) (Pi.single (vac n) 1) = true) (hc : Covers r 0 m) : Certificate r where
  start := by
    apply valid_implies _ _ (1,[(1,0)])
    rw [valid,Bool.and_eq_true,equal_true]
    refine ⟨rfl,?_⟩
    ext x
    simp [blend,(equal_true _ _).mp h]
  closed := by
    intro b i
    cases b
    · exact (hc i (Nat.zero_le _) i.isLt).1
    · exact (hc i (Nat.zero_le _) i.isLt).2.1
  pair i j := (hc i (Nat.zero_le _) i.isLt).2.2 j

end
end Theory.KitaevCut.Products.Rays
