"""Common bounds for epsilon between 71/1000 and 78/1000."""
from fractions import Fraction as F
from extensions.credit.settings import (
    CHOICES, KAPPA, LEVELS, NOISE, PLUS, TAIL, TOP, WEIGHTS, WIDTH,
)
from extensions.credit.settings import PROFILE as END

NAME = 'Band'
SPACE = 'Theory.KitaevCut.Count.Band'
TABLE = 'band'
TARGET = F(1, 500)
PROFILE = END[0], F(1024-335, 7990000), F(185, 1000), F(335, 10000)
