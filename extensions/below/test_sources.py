"""Check portable generation and the integrity checks without compiling Lean."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from extensions.below import prepare  # noqa: E402


class Sources(unittest.TestCase):
    def test_names(self):
        ext = ROOT / "extensions"
        names = []
        for script in ("inset/specialize.py", "localread/adapt.py"):
            names.extend(prepare.module(ext / script).variants(ext))
        self.assertEqual(len(names), len({k.casefold() for k in names}))
        self.assertIn("InsetEndPositivity", names)
        self.assertIn("InsetEndpoint", names)

    def test_case_collision(self):
        sources = prepare.read_list("sources")
        sources["InsetEndPoint"] = sources["InsetEndpoint"]
        with tempfile.TemporaryDirectory() as tmp, patch.object(prepare, "read_list", return_value=sources):
            with self.assertRaisesRegex(ValueError, "case-insensitive"):
                prepare.required_sources(ROOT, Path(tmp))
            self.assertFalse((Path(tmp) / "src").exists())

    def test_crlf_and_changed_input(self):
        sources = prepare.read_list("sources")
        path, _, _ = sources["TrialLine"]
        original = prepare.under
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            copy = work / "TrialLine.lean"
            copy.write_bytes(original(ROOT, path).read_bytes().replace(b"\r\n", b"\n").replace(b"\n", b"\r\n"))

            def look_up(base, relative):
                return copy if relative == path else original(base, relative)

            with patch.object(prepare, "under", side_effect=look_up):
                graph = prepare.required_sources(ROOT, work)
                self.assertEqual(len(graph), 3101)
                self.assertIn("InsetEndPositivity", graph["InsetEndFinite"])
                self.assertIn("InsetEndpoint", graph["InsetFormData"])
                self.assertNotIn(b"\r", (work / "src/TrialLine.lean").read_bytes())
                copy.write_bytes(copy.read_bytes() + b"-- unexpected change\r\n")
                with self.assertRaisesRegex(ValueError, "source mismatch for TrialLine"):
                    prepare.required_sources(ROOT, work)


if __name__ == "__main__":
    unittest.main()
