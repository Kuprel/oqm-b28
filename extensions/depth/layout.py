"""The 871-site layout and the noise estimate for just the internal gaps."""
from pathlib import Path
import re
from extensions.count import check as prior
from extensions.depth import normalized

HERE = Path(__file__).resolve().parent

# Each energy word can now extend 24 sites further. The gaps are 71 sites.
# The prefix has length 59..929. Its energy cost includes five more sites.
# In a cut pair, the prefix after the run has length 864-i, or 875-i
# at the hard end. The three interpolation losses each grow accordingly.
NUMBERS = {
    847: 871, 47: 71, 35: 59, 881: 929, 51: 75, 886: 934, 41: 65,
    840: 864, 851: 875, 1691: 1739, 1645: 1669, 846: 870,
}
NAMES = (
    'blk con blk_nat blk_mem con_mem con_eq one_blk one_con two_con κκ con_noise '
    'first_pair cut_pair blk_noise blk_few count_exists'
).split()


def specialize(text):
    """Leave the original window theorems available for the earlier intervals."""
    pattern = r'\b(' + '|'.join(map(str, NUMBERS)) + r')\b'
    text = re.sub(pattern, lambda m: str(NUMBERS[int(m[0])]), text)
    text = re.sub(r'\b(' + '|'.join(NAMES) + r')\b', lambda m: m[0]+'D', text)
    return (text.replace('K ≤ 40', 'K ≤ 64').replace('K ≤ 39', 'K ≤ 79')
            .replace('RampCert 5 40 5', 'RampCert 5 64 5')
            .replace('NoiseCert 3 1 4 39', 'NoiseCert 3 1 4 79')
            .replace('if_neg', 'ite_eq_right').replace('if_pos', 'ite_eq_left'))


def section(text, start, stop):
    a = text.index(start)
    return text[a:text.index(stop, a)]


def blocks():
    """Only the new definitions and the theorems depending on them."""
    src = (prior.SOURCE/'Layout.lean').read_text()
    text = 'import InnerGaps\n\n' + section(src, 'set_option', 'theorem emp01')
    text += section(src, '/-- Content of block', "theorem gaps'")
    text += section(src, 'theorem one_blk', '/-! ### The chain')
    text += src[src.index('/-! ### Noise'):]
    # This is only a mathematical average. Use the recursor directly to avoid
    # emitting a separate executable recursive helper in the kernel replay.
    i, j = text.index('def con ('), text.index('variable {s B : ℕ}')
    text = text[:i] + """def con (s B : ℕ) : ℕ → ℤ → ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℤ → ℕ → ℝ) (blk s B)
    (fun _ u i x => (u (2*i) x + u (2*i+1) x)/2)

theorem conSuccD {s B j : ℕ} (i : ℤ) (x : ℕ) :
    con s B (j+1) i x = (con s B j (2*i) x + con s B j (2*i+1) x)/2 := rfl

""" + text[j:]
    text = text.replace('rw [con, con,', 'rw [conSuccD, conSuccD,')
    text = text.replace('rw [con,', 'rw [conSuccD,').replace('rw [con]', 'rw [conSuccD]')
    text = text.replace('(c0+c1+c2+9*νq)', '(c0+c1+c2+9*νq-47*(νq+dν))')
    text = prior.replace(text, '    rw [κκ]; positivity', '''    rw [κκ]
    exact mul_nonneg (by positivity) (inner_noise_nonneg j hν hd hc this)''')
    text = text.replace('847*m', '847*m-47')
    text = text.replace("rw [gaps' (fun p", 'rw [inner_gaps (fun p')
    text = prior.replace(text, 'from rfl)]\n        refine (abs_sum_le_sum_abs',
                         'from rfl) h0]\n        refine (abs_sum_le_sum_abs')
    text = prior.replace(text, '''.trans (sum_le_sum fun t _ => ?_)
        exact (abs_sum_le_sum_abs _ _).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))''',
                         '''.trans ((sum_le_sum fun t _ => abs_sum_le_sum_abs _ _).trans ?_)
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)''')
    text = prior.replace(text, 'from rfl), sum_add_distrib]', 'from rfl) h0]')
    text = prior.replace(text, 'have o2 : ∑ t ∈ range m,', 'have o2 : ∑ t ∈ range (m-1),')
    text = text.replace(' + 47*m := by', ' + (47*m-47) := by').replace(' ≤ 47*m := by', ' ≤ 47*m-47 := by')
    text = prior.replace(text, '          simp; linarith\n        linarith\n      have mr', '''          simp [Nat.cast_sub (show 1 ≤ m by omega)]
          linarith
        linarith
      have mr''')
    text = prior.replace(text, '      push_cast\n      linarith\n    have q0',
                         '      rw [Nat.cast_sub (show 47 ≤ 847*m by omega)]\n      push_cast\n      linarith\n    have q0')
    return specialize(text)


def cuts():
    src = (prior.SOURCE/'Pairs.lean').read_text()
    text = 'import DepthLayout\n\n' + section(src, 'set_option', 'theorem emp_shift')
    text += section(src, 'section\nvariable', '/-- The constant')
    text += section(src, 'include C in', 'include X in') + 'end\n\n'
    text += src[src.index('theorem blk_noise'):]
    grid = (prior.HERE/'CountGrid.lean').read_text()
    text += '\nnamespace Theory.KitaevCut.Count\nopen Finset Window\n'
    text += section(grid, 'theorem count_exists', 'theorem cell_count')
    return specialize(text + 'end Theory.KitaevCut.Count\n')


def add(build):
    prior.write_module(build, 'DepthLayout', blocks())
    prior.write_module(build, 'DepthCut', cuts())


def adapt(name, src):
    """Specialize the existing count argument while sharing the count and row tests."""
    if name.endswith('Settings'):
        return src.replace('import CountRows', 'import RightGrid').replace('Spec', 'DepthSpec')
    if name.endswith('Pairs'):
        src = src.replace('import CountRows', 'import RightGrid')
        src = prior.replace(src, 'S.rowOK', 'S.sharper.rowOK')
        src = prior.replace(src, 'Spec.bound hr', 'Spec.bound_grid hr')
        src = prior.replace(src, 'Spec.loss_eq pr', 'Spec.loss_eq (S := S) pr')
        src = prior.replace(src, '(blk_mem (s := s) (B := B) ((b:ℤ)+1) x).2',
                            'right_grid (s := s) (B := B) (b := b+1) x')
        src = prior.replace(src, '      have v := Spec.bound_grid',
                            '      push_cast at right\n      have v := Spec.bound_grid')
    if name.endswith('Held'):
        src = src.replace('import Kitaev.Cut.Pairs', 'import DepthCut')
        i = src.index('/-- What the tables')
        src = src[:i] + '''def innerCost : ℚ := cQ - 71*(nuq+dnu)

theorem innerCost0 : (0:ℝ) ≤ innerCost := by
  simp only [innerCost, cQ, nuq, dnu, c12]
  norm_num

''' + src[i:]
        src = src.replace('κκ nuq dnu cQ', 'κκ nuq dnu innerCost')
        i = src.index('    have := corners (u := con')
        j = src.index('\nend Theory.KitaevCut', i)
        src = src[:i] + '''    simp only [κκ, innerCost]
    push_cast
    exact mul_le_mul_of_nonneg_left (inner_noise_mono j n1 n2 n3 m.1 m.2) (by positivity)
end
''' + src[j:]
    if name.endswith('Top'):
        src = 'import DepthLayout\n' + src
    if name.endswith('Final'):
        src = 'import DepthLevel\n' + src
        src = src.replace('104857', '78643').replace('* 0.3 +', '* 0.1 +')
        src = src.replace('Pack.level ', 'Pack.tight_level ')
        src = src.replace('1/4000000000', '1/10000000000000000')
        src = src.replace('1/130000000', '1/2000000000000000')
        src = src.replace('cQ', 'innerCost').replace('innerCost, c12', 'innerCost, cQ, c12')
    if name.endswith('Pairs'):
        return normalized.pairs(specialize(src))
    return specialize(src)


def level():
    """The cap is only used after a doubling. Keep the boundary data at full size."""
    src = (prior.SOURCE/'Level.lean').read_text()
    cap = (prior.SOURCE/'Tab.lean').read_text()
    text = 'import Kitaev.Cut.Tab\nimport Kitaev.Cut.Level\n\n'
    text += section(src, 'set_option', 'theorem top_clip')
    text += section(cap, 'theorem cap_ok', 'end Theory.KitaevCut.Pack')
    text += src[src.index('section\nvariable {X K'):]
    return (text.replace('theorem cap_ok', 'theorem tight_cap_ok')
            .replace('theorem level ', 'theorem tight_level ')
            .replace('104857', '78643').replace('0.3', '0.1'))
