"""Generate the 1,115-state series and its supporting Lean checks."""
from pathlib import Path
import sys


def generate(ext, dest, inputs):
    dest.mkdir(parents=True, exist_ok=True)
    folders = ("gains", "storage", "zerorun", "guard", "seed", "localread", "inset")
    sys.path[:0] = [str(ext / key) for key in folders]
    import specialize, adapt, dyadic, checks, zero, plan, gainplan, supply, values

    if not inputs:
        specialize.write(ext, dest)
        adapt.write(ext, dest)
        dyadic.write(ext, dest)
        blocks, groups = checks.write(dest)
        checks.collect(dest, blocks, groups)
        zero.write(dest)
        plan.layout(ext / "storage", dest)
        gainplan.layout(ext / "gains", dest, emit=False)
        return

    folder = dest / "values"
    folder.mkdir(exist_ok=True)
    series = ext / "window/series.npz"
    values.write_data(folder, series, ext / "guard/window.factor.z", 1115,
                      dyadic.FILES[1][-1], ext / "seed")
    print("Prepared seed and stability witnesses", flush=True)
    supply.write_inputs(ext / "seed", series, ext / "zerorun", folder)
    supply.write_rows(ext / "storage", folder)
    print("Prepared residual witnesses", flush=True)
    import coordinates, expand
    for i in (0, 1):
        coordinates.small(ext / "gains/data", dest, i)
    for key in expand.TAGS + expand.PARTS:
        expand.inputs(ext / "gains/data", dest, key, True)
    print("Prepared change-of-model witnesses", flush=True)


if __name__ == "__main__":
    generate(Path.cwd() / "extensions", Path(sys.argv[1]), "--inputs" in sys.argv)
