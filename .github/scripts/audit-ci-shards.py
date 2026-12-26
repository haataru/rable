#!/usr/bin/env python3
"""Audit the CI sharding migration against the exact pre-sharding workflow.

Usage (requires PyYAML): python3 .github/scripts/audit-ci-shards.py BASE_SHA
The baseline must be the monolithic verify workflow, not a sharded parent.
This local audit compares command strings, flags, predicates and former job
context; it does not claim that GitHub has executed the new workflow.
"""
import argparse
from pathlib import Path
import subprocess

import yaml

ROOT = Path(__file__).resolve().parents[2]
WORKFLOW = ".github/workflows/ci.yml"
INTEGRATIONS = ("integration_memory", "integration_collections",
                "integration_text", "integration_application")
CONSUMERS = (*INTEGRATIONS, "lean")
RUNNERS = ("compiler", "compiler_tests", *CONSUMERS)
REQUIRED = ("standalone", *RUNNERS)
SETUP = ("Install host dependencies", "Install pinned Z3")


def require(condition, message):
    if not condition:
        raise SystemExit(f"CI coverage audit failed: {message}")


def load(text):
    # Treat GitHub's `on` key and scalar expression text literally.
    return yaml.load(text, Loader=yaml.BaseLoader)


def audit(before, after):
    for key in ("name", "on", "permissions"):
        require(before[key] == after[key], f"workflow {key} changed")
    old = before["jobs"]
    new = after["jobs"]
    require(new["standalone"] == old["standalone"], "standalone matrix changed")
    require(set(new) == set(REQUIRED) | {"verify"}, "unexpected/missing verification job")
    original = old["verify"]
    migrated = [step for job in RUNNERS for step in new[job]["steps"]]
    checks = [step for step in original["steps"] if "name" in step]
    require(len(checks) == len(original["steps"]) - 1,
            "baseline has an unnamed step other than checkout")
    require(len({step["name"] for step in checks}) == len(checks),
            "baseline step names are ambiguous")
    for check in checks:
        name = check["name"]
        matches = [step for step in migrated if step.get("name") == name]
        expected = len(RUNNERS) if name in SETUP else 1
        require(len(matches) == expected, f"{name}: expected {expected} executions")
        require(all(step == check for step in matches), f"{name}: command or predicate changed")
    for job in RUNNERS:
        current = new[job]
        for key in ("runs-on", "timeout-minutes", "defaults", "env"):
            require(current[key] == original[key], f"{job}: original {key} changed")
        require(current["steps"][0] == original["steps"][0], f"{job}: checkout changed")
        for key in ("if", "continue-on-error"):
            require(key not in current, f"{job}: unexpected {key}")
        require(all("continue-on-error" not in step and "if" not in step
                    for step in current["steps"]), f"{job}: conditional/error suppression")
        for name in SETUP:
            require(sum(step.get("name") == name for step in current["steps"]) == 1,
                    f"{job}: missing pinned setup")
    for job in CONSUMERS:
        require(new[job].get("needs") == "compiler", f"{job}: wrong dependency")
        require(sum(step.get("uses") == "actions/download-artifact@v4" for step in new[job]["steps"]) == 1,
                f"{job}: missing same-run compiler download")
    gate = new["verify"]
    require(set(gate.get("needs", [])) == set(REQUIRED), "verify gate omitted a job")
    require(gate.get("if") == "${{ always() }}", "verify gate can be skipped after failure")
    require(len(gate["steps"]) == 1 and "if" not in gate["steps"][0]
            and "continue-on-error" not in gate and "continue-on-error" not in gate["steps"][0],
            "verify gate is conditional or suppresses failure")
    reported = set(gate["steps"][0]["env"].values())
    require(reported == {f"${{{{ needs.{job}.result }}}}" for job in REQUIRED},
            "verify gate does not receive each prerequisite result")
    print(f"Preserved {len(checks)-len(SETUP)} named verification/build steps exactly once, "
          f"{len(SETUP)} setup steps on each of {len(RUNNERS)} Linux jobs, "
          f"and all {len(old['standalone']['steps'])} standalone matrix steps.")
    for job in CONSUMERS:
        names = {step.get("name") for step in new[job]["steps"]}
        count = sum(step["name"] in names for step in checks if step["name"] not in SETUP)
        print(f"{job}: {count} original steps")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", help="Git commit containing the old monolithic workflow")
    args = parser.parse_args()
    old = subprocess.check_output(["git", "-C", str(ROOT), "show",
                                   f"{args.baseline}:{WORKFLOW}"], text=True)
    audit(load(old), load((ROOT / WORKFLOW).read_text(encoding="utf-8")))


if __name__ == "__main__":
    main()
