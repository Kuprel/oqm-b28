import RenewalEndGrade

/-!
# Equations on the three surviving boundary matrices

Only the center matrix and its two one-letter neighbors occur.
Each equation follows by multiplying a finite relation between the
ports on the corresponding side of the split.
-/

set_option autoImplicit false
namespace Theory.KitaevCut.Renewal.Ends
open Matrix
noncomputable section

structure Side (I L : Type) where
  ports : Ports I L
  col : I → Series
  large : L → Series
  tag : I → ℝ
  vac : Matrix Unit I ℝ
  drop : Matrix I I ℝ
  bit : Bool → Matrix I I ℝ

variable {I J L R : Type}

def sectionEq [Fintype I] (a : Side I L) (x y z : Matrix I J ℝ) :=
  a.drop * x = a.bit false * y + a.bit true * z

structure Visible [Fintype I] [Fintype J] (a : Side I L) (b : Side J R)
    (s : ℝ) (x y z : Matrix I J ℝ) : Prop where
  vacant : a.vac * x * b.vacᵀ = 0
  before : sectionEq a x y z
  after : sectionEq b xᵀ yᵀ zᵀ
  center : Sector a.tag b.tag s x
  zero : Sector a.tag b.tag s y
  one : Sector a.tag b.tag (-s) z

variable [Fintype I] [Fintype J] [Fintype L] [Fintype R]

structure Sound (a : Side I L) (left : Bool) : Prop where
  read : Reads a.vac a.col
  grade : ∀ i, Pure (a.tag i) (a.col i)
  encode : Encodes a.ports a.col a.large left
  relation : a.drop * a.ports.root =
    a.bit false * a.ports.child false + a.bit true * a.ports.child true

variable {a : Side I L} {b : Side J R} {n : ℕ} {h : Series} {s : ℝ}

theorem sections (ha : Sound a true) (hb : Sound b false)
    {X : Word → Matrix I J ℝ} {Y : Matrix L R ℝ} (hl : Link a.ports b.ports X [] Y) :
    sectionEq a (X []) (X [false]) (X [true]) ∧
    sectionEq b (X [])ᵀ (X [false])ᵀ (X [true])ᵀ := by
  constructor
  · rw [sectionEq,← hl.center,← hl.before false,← hl.before true]
    simp only [← Matrix.mul_assoc,ha.relation,Matrix.add_mul]
  · have h0 := hl.after false
    have h1 := hl.after true
    simp only [List.nil_append] at h0 h1
    rw [sectionEq,← hl.center,← h0,← h1]
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,← Matrix.mul_assoc,
      hb.relation,Matrix.add_mul]

def states (a : Side I L) (b : Side J R) (n : ℕ) (h : Series) :=
  split (along n h) a.col b.col

omit [Fintype I] [Fintype J] [Fintype L] [Fintype R] in
theorem states_short (a : Side I L) (b : Side J R) (n : ℕ) (h : Series) :
    shortState n (states a b n h) := finite_split _ _ _ _

theorem states_link (ha : Sound a true) (hb : Sound b false) (n : ℕ) (h : Series)
    (w : Word) : ∃ Y, Link a.ports b.ports (states a b n h) w Y :=
  ⟨_,linked ha.encode hb.encode _ _⟩

theorem visible (ha : Sound a true) (hb : Sound b false) (hh : Pure s h)
    (hn : Stops n h) (h0 : h [] = 0) :
    Visible a b s (states a b n h []) (states a b n h [false]) (states a b n h [true]) := by
  obtain ⟨Y,hy⟩ := states_link ha hb n h []
  obtain ⟨hl,hr⟩ := sections ha hb hy
  have hs := sector ha.grade hb.grade hh n
  refine ⟨?_,hl,hr,?_,?_,?_⟩
  · rw [states,extract ha.read hb.read hn,h0]
    rfl
  · simpa only [states,sign,mul_one] using hs []
  · simpa only [states,sign,mul_one] using hs [false]
  · simpa only [states,sign,mul_neg_one] using hs [true]

end
end Theory.KitaevCut.Renewal.Ends
