"""Regression checks for the finite determinant calculation."""
import importlib.util
import unittest
from unittest.mock import patch

from extensions.roots import finite


def pauli_row(n, e, x):
    """Expand in bit flips and diagonal signs without block recursion."""
    row = {}
    phase = 1
    for j in reversed(range(n)):
        bit = 1 << j
        # Z on the preceding bits, then e X at this bit.
        y = x ^ bit
        row[y] = row.get(y, 0) + phase * e
        # -(I-Z) times the next flip. The final flip is the identity.
        if x & bit:
            y = x ^ (bit >> 1)
            row[y] = row.get(y, 0) - 2 * phase
            phase = -phase
    row[x] = row.get(x, 0) + (e - 1) * phase
    return row


class FiniteDeterminant(unittest.TestCase):
    def test_charge(self):
        for n in range(11):
            for e in (0, 1, 7):
                with self.subTest(n=n, e=e):
                    rows = [pauli_row(n, e, x) for x in range(2**n)]
                    self.assertEqual(finite.charge(n, e), rows)

    def test_small_polynomials(self):
        self.assertEqual(finite.polynomial(0, False), [1, -1])
        self.assertEqual(finite.polynomial(1, False), [1, 0, -2])
        self.assertEqual(finite.evaluate([1, 0, -2], 7, 5), -1)

    def test_inconclusive_does_not_pass(self):
        # (t-1)(t-2) has two positive roots.
        with patch.object(finite, "polynomial", return_value=[1, -3, 2]):
            with self.assertRaisesRegex(ArithmeticError, "inconclusive"):
                finite.check(1, False)

    @unittest.skipUnless(importlib.util.find_spec("flint"), "requires python-flint")
    def test_all_coefficients(self):
        for n in range(9):
            with self.subTest(n=n):
                self.assertEqual(finite.polynomial(n, False), finite.polynomial(n, True))
