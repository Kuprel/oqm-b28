# Strict local slopes through eighteen free bits

[Seventeen](SiteBitsN17.lean) · [Eighteen and all smaller cuts](SiteBitsN18.lean) · [Check](check.py) · [Kernel replay](records/replay.log)

Lean verifies the [local slope and determinant test](../sitebits/README.md) for another 33 interior sites. Together with the smaller cuts this covers all 153 choices of $0<i<n\le18$. At any positive root of $\det D_n(t)=0$ each interior contribution $u^{\mathsf T}\gamma_i u$ is strictly positive for the positive unit kernel vector. The directed determinant $\det(D_n(t)+r L_i)$ stays nonzero for all real $r>0$.

The [root enclosures](../cutfast/README.md) fix the intervals for 17 and 18 free bits. Each proof checks a separate integer witness for each site at both ends of its interval. The [packed test](../sitebits/SiteBitsResult.lean) turns these checks into exact inequalities at the root. The [bulk implication](../sitebits/SiteBitsResult.lean) still requires arbitrarily large cuts.

## Reproduction

With the base Lean library built and Python 3.12, NumPy 2 and SciPy available, run at the repository root

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
nice -n 10 lake env python3 -B extensions/sitemore/check.py
~~~

Allow several tens of GiB of memory. The checker rebuilds the dependencies and calls the [candidate generator](../sitebits/generate.py) in a temporary directory. The numerical search may give different vectors on different machines. Lean checks each proposal, [audits](SiteMoreAudit.lean) the 37 new statements and replays all 103 declarations from these two modules.
