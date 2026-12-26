"""Style checks: header, module docstring, line length, forbidden words, complete imports."""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
errors = []
modules = set()
for folder in ("QMellin", "QMellinTest"):
    for path in sorted((ROOT / folder).rglob("*.lean")):
        text = path.read_text(encoding="utf8")
        name = path.relative_to(ROOT)
        modules.add(".".join(name.with_suffix("").parts))
        if not text.startswith("/-\nCopyright (c)"):
            errors.append(f"{name}: missing copyright header")
        if "/-!\n# " not in text:
            errors.append(f"{name}: missing module docstring")
        code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        for word in ("sorry", "admit", "axiom", "native_decide"):
            if re.search(rf"\b{word}\b", code):
                errors.append(f"{name}: forbidden word '{word}'")
        for i, line in enumerate(text.split("\n"), 1):
            if len(line) > 100:
                errors.append(f"{name}:{i}: line longer than 100 characters")
            if line != line.rstrip():
                errors.append(f"{name}:{i}: trailing whitespace")
imported = set()
for root in ("QMellin.lean", "QMellinTest.lean"):
    imported |= set(re.findall(r"^import (\S+)", (ROOT / root).read_text(encoding="utf8"), re.M))
for module in sorted(modules - imported):
    errors.append(f"{module} is not imported by a root file")
print("\n".join(errors) if errors else f"style: {len(modules)} files checked, no problems")
sys.exit(bool(errors))
