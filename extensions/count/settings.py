"""Rational constants for the count calculation."""

from fractions import Fraction as F

TOP = F(33, 500)
PROFILE = F('0.562'), F('0.000086'), F('0.20'), F('0.0653')
SLOPE, ORIGIN, LIP = F(4), F(8, 25), F(23, 20)
HIGH, RATE = F(689, 1700), F(2609073, 500000000)
LEVELS = 14
WIDTH, TAIL = F(1, 1950), F(1, 375)
TARGET = F(9, 1000)
NAME = "Count"
SPACE = "Theory.KitaevCut.Count"
TABLE = "tables"
KAPPA = F(1, 9300000)
SLACK = F(107, 100)

# Left center, left width, right center, right width.
CHOICES = [
    (69, 402, 185, 602), (87, 265, 141, 338), (103, 205, 132, 250),
    (108, 166, 125, 175), (111, 138, 125, 140), (114, 118, 123, 108),
    (115, 102, 124, 100), (116, 89, 124, 81), (116, 76, 123, 73),
    (116, 69, 123, 60), (117, 57, 122, 48), (114, 45, 124, 38),
    (117, 40, 122, 35), (118, 35, 121, 30),
]
