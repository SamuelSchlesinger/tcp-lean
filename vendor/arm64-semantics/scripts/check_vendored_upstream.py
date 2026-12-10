#!/usr/bin/env python3
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

"""Audits vendored Lean libraries under `third_party/` against their pinned upstream commits.

  scripts/check_vendored_upstream.py
      Fetches the pinned upstream SHAs into a temporary directory and verifies provenance,
      verbatim LICENSE/NOTICE files, untouched upstream headers, MODIFICATIONS.md completeness,
      and Apache-2.0 §4(b) `-- Modified by Google LLC:` markers.

  scripts/check_vendored_upstream.py --upstream-iris <dir>
      Runs the same verification against a pre-fetched local clone checked out at the pinned SHA.
"""

from __future__ import annotations

import argparse
import dataclasses
import pathlib
import re
import subprocess
import sys
import tempfile


@dataclasses.dataclass(frozen=True)
class VendoredLibSpec:
    name: str
    vendor_rel_dir: str
    upstream_url: str
    upstream_sha: str
    upstream_lean_subdir: str
    verbatim_files: tuple[str, ...]
    required_readme_substrings: tuple[str, ...]


SPECS: tuple[VendoredLibSpec, ...] = (
    VendoredLibSpec(
        name="iris-lean",
        vendor_rel_dir="third_party/iris-lean-391b22c6",
        upstream_url="https://github.com/leanprover-community/iris-lean.git",
        upstream_sha="391b22c69f63169c3b1c9dbb0ff736ebeef6514f",
        upstream_lean_subdir="Iris",
        verbatim_files=("LICENSE", "NOTICE"),
        required_readme_substrings=(
            "https://github.com/leanprover-community/iris-lean",
            "391b22c69f63169c3b1c9dbb0ff736ebeef6514f",
            "Apache",
            "https://gitlab.mpi-sws.org/iris/iris/",
        ),
    ),
)

MOD_TABLE_ROW_RE = re.compile(r"^\|\s*`([^`]+\.lean)`\s*\|")
GOOGLE_MARKER_PREFIX = "-- Modified by Google LLC: "


def repo_root() -> pathlib.Path:
    return pathlib.Path(__file__).resolve().parent.parent


def checkout_upstream(url: str, sha: str, dest: pathlib.Path) -> None:
    subprocess.run(
        ["git", "init", "--quiet", str(dest)],
        check=True,
    )
    subprocess.run(
        ["git", "-C", str(dest), "remote", "add", "origin", url],
        check=True,
    )
    subprocess.run(
        ["git", "-C", str(dest), "fetch", "--quiet", "--depth", "1", "origin", sha],
        check=True,
    )
    subprocess.run(
        ["git", "-C", str(dest), "checkout", "--quiet", "FETCH_HEAD"],
        check=True,
    )


def extract_leading_block_comment(text: str) -> str | None:
    """Returns the leading `/- ... -/\\n` block comment if present at byte 0."""
    if not text.startswith("/-\n"):
        return None
    end = text.find("\n-/\n")
    if end == -1:
        return None
    return text[: end + len("\n-/\n")]


def parse_modifications_md(mod_md: pathlib.Path, errors: list[str]) -> set[str]:
    listed: set[str] = set()
    for lineno, line in enumerate(mod_md.read_text(encoding="utf-8").splitlines(), 1):
        m = MOD_TABLE_ROW_RE.match(line.strip())
        if m:
            rel = m.group(1)
            if rel in listed:
                errors.append(f"{mod_md}:{lineno}: duplicate entry `{rel}` in MODIFICATIONS.md")
            listed.add(rel)
    return listed


def verify_spec(
    root: pathlib.Path, spec: VendoredLibSpec, upstream_dir: pathlib.Path
) -> tuple[int, int, list[str]]:
    """Returns `(total_lean_files, modified_lean_files, errors)`."""
    errors: list[str] = []
    vendor_dir = root / spec.vendor_rel_dir
    if not vendor_dir.is_dir() and (root.parent / spec.vendor_rel_dir).is_dir():
        vendor_dir = root.parent / spec.vendor_rel_dir
    if not vendor_dir.is_dir():
        return 0, 0, [f"{spec.vendor_rel_dir}: directory does not exist"]

    actual_sha = subprocess.check_output(
        ["git", "-C", str(upstream_dir), "rev-parse", "HEAD"], text=True
    ).strip()
    if actual_sha != spec.upstream_sha:
        errors.append(
            f"{spec.name}: upstream clone at {upstream_dir} is at {actual_sha}, expected {spec.upstream_sha}"
        )
        return 0, 0, errors

    # Check README.md and MODIFICATIONS.md
    readme = vendor_dir / "README.md"
    mod_md = vendor_dir / "MODIFICATIONS.md"
    if not readme.is_file():
        errors.append(f"{spec.vendor_rel_dir}/README.md: missing required provenance README")
    else:
        readme_text = readme.read_text(encoding="utf-8")
        for needle in spec.required_readme_substrings:
            if needle not in readme_text:
                errors.append(
                    f"{spec.vendor_rel_dir}/README.md: missing required provenance string `{needle}`"
                )

    if not mod_md.is_file():
        errors.append(f"{spec.vendor_rel_dir}/MODIFICATIONS.md: missing required modifications log")
        listed_mods: set[str] = set()
    else:
        listed_mods = parse_modifications_md(mod_md, errors)

    # Check verbatim LICENSE / NOTICE
    for vf in spec.verbatim_files:
        v_path = vendor_dir / vf
        u_path = upstream_dir / vf
        if not v_path.is_file():
            errors.append(f"{spec.vendor_rel_dir}/{vf}: missing verbatim upstream file")
        elif not u_path.is_file():
            errors.append(f"{spec.name}: upstream missing expected `{vf}`")
        elif v_path.read_bytes() != u_path.read_bytes():
            errors.append(f"{spec.vendor_rel_dir}/{vf}: differs from upstream `{vf}` at {spec.upstream_sha}")

    allowed_meta = set(spec.verbatim_files) | {"README.md", "MODIFICATIONS.md"}
    lean_rels: list[str] = []
    for p in sorted(vendor_dir.rglob("*")):
        if p.is_dir():
            continue
        rel = p.relative_to(vendor_dir).as_posix()
        if rel in allowed_meta:
            continue
        if rel.endswith(".lean"):
            lean_rels.append(rel)
        else:
            errors.append(f"{spec.vendor_rel_dir}/{rel}: unexpected non-Lean file in vendored directory")

    upstream_lean_root = (
        upstream_dir / spec.upstream_lean_subdir if spec.upstream_lean_subdir else upstream_dir
    )
    actual_mods: set[str] = set()
    for rel in lean_rels:
        v_file = vendor_dir / rel
        u_file = upstream_lean_root / rel
        if not u_file.is_file():
            errors.append(
                f"{spec.vendor_rel_dir}/{rel}: does not exist in upstream {spec.name}@{spec.upstream_sha} (first-party files must live outside `third_party/`)"
            )
            continue

        v_text = v_file.read_text(encoding="utf-8")
        u_text = u_file.read_text(encoding="utf-8")

        if "Copyright 2026 Google LLC" in v_text:
            errors.append(
                f"{spec.vendor_rel_dir}/{rel}: contains a Google copyright header (leave upstream headers untouched)"
            )

        u_hdr = extract_leading_block_comment(u_text)
        if u_hdr is None:
            errors.append(f"{spec.name}: upstream `{rel}` lacks expected leading `/- ... -/` header")
            continue
        if not v_text.startswith(u_hdr):
            errors.append(
                f"{spec.vendor_rel_dir}/{rel}: upstream copyright header was altered or displaced"
            )
            continue

        after_hdr = v_text[len(u_hdr) :]
        first_line_after_hdr = after_hdr.splitlines()[0] if after_hdr else ""
        has_marker = (
            first_line_after_hdr.startswith(GOOGLE_MARKER_PREFIX)
            and len(first_line_after_hdr[len(GOOGLE_MARKER_PREFIX) :].strip()) > 0
        )

        if v_text == u_text:
            if has_marker:
                errors.append(
                    f"{spec.vendor_rel_dir}/{rel}: unmodified file carries `{GOOGLE_MARKER_PREFIX}`"
                )
        else:
            actual_mods.add(rel)
            if not has_marker:
                errors.append(
                    f"{spec.vendor_rel_dir}/{rel}: modified from upstream but lacks `{GOOGLE_MARKER_PREFIX}<reason>` on the line immediately below the upstream header"
                )

    for missing in sorted(actual_mods - listed_mods):
        errors.append(
            f"{spec.vendor_rel_dir}/{missing}: differs from upstream but is NOT listed in {spec.vendor_rel_dir}/MODIFICATIONS.md"
        )
    for stale in sorted(listed_mods - actual_mods):
        errors.append(
            f"{spec.vendor_rel_dir}/MODIFICATIONS.md: lists `{stale}`, which is identical to upstream or missing"
        )

    return len(lean_rels), len(actual_mods), errors


def main() -> int:
    parser = argparse.ArgumentParser(
        prog="scripts/check_vendored_upstream.py",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        description=(
            "Audit vendored Lean libraries under `third_party/` against their pinned upstream commits.\n\n"
            "Usage:\n"
            "  scripts/check_vendored_upstream.py [--root DIR] [--upstream-iris DIR]\n\n"
            "Examples:\n"
            "  scripts/check_vendored_upstream.py\n"
            "  scripts/check_vendored_upstream.py --upstream-iris /path/to/iris-lean"
        ),
    )
    parser.add_argument(
        "--root",
        type=pathlib.Path,
        default=repo_root(),
        help="Repository root directory (defaults to parent of scripts/).",
    )
    parser.add_argument(
        "--upstream-iris",
        type=pathlib.Path,
        default=None,
        help="Optional pre-fetched upstream iris-lean git checkout at the pinned SHA.",
    )
    args = parser.parse_args()

    root = args.root.resolve()
    overrides = {
        "iris-lean": args.upstream_iris.resolve() if args.upstream_iris else None,
    }

    all_errors: list[str] = []
    summaries: list[str] = []
    with tempfile.TemporaryDirectory(prefix="check-vendored-upstream-") as tmp:
        tmp_path = pathlib.Path(tmp)
        for spec in SPECS:
            up_dir = overrides[spec.name]
            if up_dir is None:
                up_dir = tmp_path / spec.name
                checkout_upstream(spec.upstream_url, spec.upstream_sha, up_dir)
            total, modified, errs = verify_spec(root, spec, up_dir)
            all_errors.extend(errs)
            summaries.append(
                f"{spec.vendor_rel_dir}: {total} .lean files ({total - modified} verbatim, {modified} modified) vs {spec.upstream_sha[:12]}"
            )

    if all_errors:
        for err in all_errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1

    for s in summaries:
        print(f"OK: {s}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
