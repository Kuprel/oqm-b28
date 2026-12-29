"""Emit the local costs, kernel comparisons and the assembly proof for all levels."""
from unittest.mock import patch

from extensions.peak import check as peak

prior = peak.band.prior
tables = prior.tables


def sides(level, j):
    tl, sl, wl, tr, sr, wr, shift, width, *c = level
    left = " ".join(map(str, (tl, sl, wl, shift, width, *c[4:])))
    right = " ".join(map(str, (tr, sr, wr, shift, width, *c[:4])))
    return (f"Zone.sideL ones high {left} VC{j} WR{j} VR{j+1}",
            f"Zone.sideR ones high {right} VC{j} WC{j}")


def tests(writer, kind):
    """Reuse the packed rows, columns and ends and specialize the two gate checks."""
    levels = kind.data["levels"]

    class Unchanged:
        @staticmethod
        def write(name, *args):
            if not name.startswith(kind.prefix+"TableStep"):
                writer.write(name, *args)

    references = [[v[i] for i in (0, 2, 3, 5, 8, 9, 12, 13)] for v in levels]
    original_tests(Unchanged, kind._replace(data=kind.data | {"levels": references}))
    count = tables.SIZE // tables.PARTS
    for j, level in enumerate(levels):
        left, right = sides(level, j)
        imports = [kind.prefix+t for t in ("TableConstants", f"Table{j}", f"Table{j+1}")]
        for k in range(tables.PARTS):
            row = f"(Nat.add {k*count} p)"
            body = tables.every(f"right{j}_{k}", f"every ({right} {row}) 200", count)
            body += tables.every(f"left{j}_{k}", f"every ({left} {row}) 200", count)
            writer.write(f"{kind.prefix}TableStep{j}_{k}", [*imports, "ZoneGate"], body, kind.space, kind.also)


original_tests = tables.tests


def joined(kind):
    parts = range(tables.PARTS)
    names = "Zone.reserve, Zone.extra, Zone.q, Zone.rate, Zone.loss, " + kind.numbers
    paid = f"by constructor <;> simp only [{names}] <;> norm_num"
    body = ""
    for j, nums in enumerate(kind.data["levels"]):
        left, right = sides(nums, j)
        body += f"""theorem level{j} : Lev {j} VC{j} WR{j} WC{j} VR{j+1} VC{j+1}
    {" ".join(map(str, nums))} where
  hD := by norm_num
  movement := by norm_num
  hL := by norm_num
  hR := by norm_num
  vV := rows_ok mask_eq smallVC{j}
  vR := rows_ok mask_eq smallWR{j}
  vC := rows_ok mask_eq smallWC{j}
  vV' := rows_ok mask_eq smallVR{j+1}
  cap := cap_ok high_eq cap_eq (rows_ok mask_eq smallVR{j+1}) cap{j+1}
  tW := ev2 turnW{j}
  tV := ev2 turnV{j+1}
  hr := by
    rw [← ones_eq, ← high_eq]
    exact chunks (F := {right})
      {" ".join(f"right{j}_{k}" for k in parts)}
  hl := by
    rw [← ones_eq, ← high_eq]
    exact chunks (F := {left})
      {" ".join(f"left{j}_{k}" for k in parts)}
  payR := {paid}
  payL := {paid}

"""
    return body


def library(build, settings, folder):
    write = prior.write_module

    def specialize(b, name, text):
        if name == settings.NAME+"Final":
            b.copy(folder / (name+".lean"))
        else:
            write(b, name, text)

    with patch.object(tables, "tests", tests), patch.object(tables, "joined", joined), \
            patch.object(prior, "write_module", specialize):
        peak.library(build, settings, folder)
