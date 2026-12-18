"""Verify the recorded source digests and the relation between statements and proofs."""
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parent
spec = json.loads((root / "goals.json").read_text())
goals = {item["goal"]: item for item in spec["goals"]}
manifest = json.loads((root / "checks.json").read_text())


def require(condition, name):
    if not condition:
        raise ValueError(f"Snapshot mismatch in {name}")


def digest(path):
    return "sha256:" + hashlib.sha256(path.read_bytes()).hexdigest()


def contexts(goal):
    if goal == spec["swarm"]:
        return [spec["context"]]
    row = goals[goal]
    ancestors = contexts(row["parent"])
    if "context" in row:
        ancestors.append(row["context"])
    return ancestors


for record in manifest["checks"]:
    source = root / "proofs" / record["source"]
    evidence = root / "checks" / source.stem
    ran = record["ran"]
    require(digest(source) == ran["file"], source)
    for module, expected in record["modules"].items():
        require(digest(evidence / module) == expected, module)
    compiled = (evidence / "SJProof.lean").read_text()
    require(source.read_text() in compiled, source.name)
    require("theorem SJGoal.check : SJGoal.stmt := " + ran["theorem"] in compiled, source.name)
    assumptions = record.get("assumes", [])
    goal_ids = [ran["goal"], *assumptions]
    modules = ["SJParent" if assumptions else "SJStatement"]
    modules += [f"SJPremise{i + 1}" for i in range(len(assumptions))]
    for goal_id, module in zip(goal_ids, modules):
        statement = (evidence / (module + ".lean")).read_text()
        require(goals[goal_id]["statement"] in statement, module)
        for context in reversed(contexts(goal_id)):
            if assumptions:
                parent_module = statement.splitlines()[0].removeprefix("import ")
                require(parent_module.startswith("SJContext"), module)
                statement = (evidence / (parent_module + ".lean")).read_text()
            require(context in statement, module)
        for dependency in spec["imports"]:
            require("import " + dependency in statement, module)
    judge = json.loads((evidence / "judge.log").read_text().removeprefix("sj-judge "))
    require(judge == record["judge"] and judge["status"] == "checked", source)
    require(set(judge["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}, source)
    print(f"{source.name} matches the recorded check")
