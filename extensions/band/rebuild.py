#!/usr/bin/env python3
"""Recompute the 20 tables for the parameter interval."""
import sys
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from extensions.credit import rebuild as credit  # noqa: E402
from extensions.band import settings  # noqa: E402


def tables(cfg):
    prior = credit.prior
    with patch.object(prior, "costs", credit.costs), patch.object(prior, "reach", cfg):
        with patch.object(prior, "base", credit.base), patch.object(prior, "CAP", 78643):
            return prior.rebuild(cfg)


def check(cfg, folder):
    with patch.object(credit.prior, "HERE", folder):
        stored = credit.prior.read(cfg.TABLE)
    if tables(cfg) != stored:
        raise SystemExit("Reconstructed tables differ.")
    print(f"Reproduced all {200*200*(1+2*cfg.LEVELS):,} entries, rounding constants and the final fit.")


if __name__ == "__main__":
    check(settings, HERE)
