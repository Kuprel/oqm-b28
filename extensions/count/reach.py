"""Second interval and its common rational profile."""
from fractions import Fraction as F
NAME = "Reach"
SPACE = "Theory.KitaevCut.Count.Reach"
TABLE = "reach"
TOP = F(17, 250)
LEVELS = 20
WIDTH = F(1, 14000)
TAIL = F(1, 2850)
KAPPA = F(1, 570000000)
TARGET = F(1, 4096)
PROFILE = F(2701, 5000), F(9931, 100000000), F(39, 200), F(131, 2500)
NOISE = F(5249, 250000), F(84231, 1000000), F(515721, 100000)
SLOPE = F(15, 4)
ORIGIN = F(2, 5)
LIP = F(9, 8)
HIGH = F(116, 225)
SLACK = F(221, 200)
RATE = F(2288019, 500000000)

# Left center, left width, right center, right width.
CHOICES = [
    (41, 565, 217, 806), (77, 333, 169, 453), (101, 247, 137, 285),
    (112, 202, 132, 198), (114, 165, 130, 158), (115, 139, 128, 133),
    (117, 122, 128, 107), (119, 111, 126, 97), (120, 89, 127, 82),
    (120, 80, 127, 70), (119, 69, 127, 61), (123, 56, 126, 50),
    (121, 52, 126, 48), (121, 46, 125, 37), (119, 40, 126, 29),
    (118, 25, 124, 22), (118, 23, 124, 17), (121, 23, 123, 21),
    (118, 14, 122, 21), (121, 12, 123, 10),
]
