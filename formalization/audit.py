"""Check new Lean axiom output against the versioned central inventory."""
from pathlib import Path
import json
import re

STANDARD = {"propext", "Quot.sound", "Classical.choice"}
ROW = re.compile(r"'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")


def declarations(text):
    return re.findall(r"^#print axioms ([\w.]+)$", text, re.M)


def transcript(text, expected):
    rows = ROW.findall(text)
    if not expected or len(expected) != len(set(expected)):
        raise ValueError("Empty or duplicate axiom audit input")
    if [name for name, _ in rows] != list(expected):
        raise ValueError("Missing, repeated or unexpected declaration in the axiom transcript")
    for name, axioms in rows:
        unexpected = {a.strip() for a in axioms.split(",") if a.strip()} - STANDARD
        if unexpected:
            raise ValueError(f"Additional axiom dependencies for {name}: {sorted(unexpected)}")
    return {name: sorted(a.strip() for a in axioms.split(",") if a.strip()) for name, axioms in rows}


def central(root: Path, text: str):
    expected = declarations((root / "Axioms.lean").read_text("utf-8"))
    baseline = transcript((root / "AXIOMS.txt").read_text("utf-8"), expected)
    actual = transcript(text, expected)
    if len(baseline) != 62 or actual != baseline:
        raise ValueError("Audit differs from the 62 declarations of the v1.1.0 baseline")
    return actual


def sites(root):
    """Bind every module-local query to its own source line and compiler log."""
    result = []
    for source in sorted(root.glob("*.lean")):
        commands = {i: m.group(1) for i, line in enumerate(source.read_text("utf-8").splitlines(), 1)
                    if (m := re.fullmatch(r"#print axioms ([\w.]+)", line))}
        if not commands:
            continue
        trace = root / ".lake/build/lib/lean" / source.with_suffix(".trace").name
        entries = json.loads(trace.read_text("utf-8"))["log"]
        for entry in entries:
            if entry["level"] != "info":
                continue
            m = re.match(re.escape(source.name) + r":(\d+):\d+: ", entry["message"])
            if not m or not ROW.match(entry["message"], m.end()):
                continue
            line = int(m.group(1))
            query = commands.pop(line, None)
            full_name = ROW.match(entry["message"], m.end()).group(1)
            if not query or (full_name != query and not full_name.endswith("." + query)):
                raise ValueError(f"Unexpected query in {source.name}:{line}")
            actual = transcript(entry["message"][m.end():], [full_name])
            result.append(dict(module=source.stem, line=line, declaration=full_name, axioms=actual[full_name]))
        if commands:
            raise ValueError(f"Missing axiom queries in {source.name}: {list(commands)}")
    return result
