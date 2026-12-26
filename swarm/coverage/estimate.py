"""Estimate Lean source footprints. Standard library only, Python 3.9+."""

import argparse
import json
from collections import defaultdict
from pathlib import Path


def module_source(project, generated, module):
    parts = module.split(".")
    if any(not part or "/" in part or "\\" in part or ":" in part for part in parts):
        raise ValueError(f"Bad module name {module!r}")
    root = {
        "Ray": project / ".lake/packages/ray",
        "Carleson": project / "ported",
        "NoWanderingDomains": project / "ported",
        "CoverageSplit": generated,
    }.get(parts[0], project)
    path = root.joinpath(*parts).with_suffix(".lean").resolve()
    if not path.is_relative_to(root.resolve()):
        raise ValueError(f"Module outside its source directory: {module}")
    return path


def source_segments(project, generated, by_module):
    """Yield disjoint source intervals with all the names that use them."""
    for module, uses in by_module.items():
        lines = module_source(project, generated, module).read_bytes().splitlines(True)
        prefix = [0]
        for line in lines:
            prefix.append(prefix[-1] + len(line))
        events = defaultdict(list)
        for start, end, owner in uses:
            if not 1 <= start <= end <= len(lines) + 1:
                raise ValueError(f"Unexpected range in {module}, check the source revision")
            events[start - 1].append((True, owner))
            events[min(end, len(lines))].append((False, owner))
        last = 0
        active = set()
        for stop in sorted(events):
            if active:
                yield module, prefix[stop] - prefix[last], tuple(active)
            for added, owner in events[stop]:
                if added:
                    active.add(owner)
                else:
                    active.discard(owner)
            last = stop


class Graph:
    def __init__(self, project, manifest):
        with manifest.open(encoding="utf-8") as stream:
            rows = sorted(map(json.loads, stream))
        self.rows = rows
        self.ids = {row[2]: row[0] for row in rows}
        if len(self.ids) != len(rows) or any(i != row[0] for i, row in enumerate(rows)):
            raise ValueError("Missing or duplicate declaration")
        self.proofs = {}
        self.edges = [[] for _ in rows]
        by_module = defaultdict(list)
        for i, module, _, kind, start, end, types, bodies in rows:
            self.edges[i].extend(types)
            owner = i
            if kind == "thm":
                # Cutting this node keeps the theorem type reachable.
                owner = self.proofs[i] = len(self.edges)
                self.edges[i].append(owner)
                self.edges.append(bodies)
            else:
                self.edges[i].extend(bodies)
            if start:
                by_module[module].append((start, end, owner))
        self.parents = [[] for _ in self.edges]
        for i, links in enumerate(self.edges):
            for j in links:
                self.parents[j].append(i)
        self.spans = list(source_segments(project, manifest.parent, by_module))

    def declaration(self, name):
        if name not in self.ids:
            raise ValueError(f"No recorded declaration named {name}")
        return self.ids[name]

    def cut(self, names):
        result = set()
        for name in names:
            i = self.declaration(name)
            if i not in self.proofs:
                raise ValueError(f"Can cut theorem bodies only: {name}")
            result.add(self.proofs[i])
        return result

    def join(self, roots):
        """Append a synthetic root so that shared spans count once."""
        root = len(self.edges)
        self.edges.append(list(roots))
        self.parents.append([])
        for node in roots:
            self.parents[node].append(root)
        return root

    def traverse(self, root, skip):
        """Reverse postorder from the target, without assuming acyclicity."""
        seen, order = set(), []
        todo = [(root, False)]
        while todo:
            node, done = todo.pop()
            if done:
                order.append(node)
            elif node not in seen and node not in skip:
                seen.add(node)
                todo.append((node, True))
                todo.extend((v, False) for v in self.edges[node] if v not in seen)
        return order[::-1]

    def footprint(self, root, skip):
        reached = set(self.traverse(root, skip))
        return sum(self.by_module(reached).values())

    def by_module(self, reached):
        sizes = defaultdict(int)
        for module, length, owners in self.spans:
            if not reached.isdisjoint(owners):
                sizes[module] += length
        return sizes

    def savings(self, root, skip):
        """Sum bytes lost if each further theorem body is removed individually."""
        order = self.traverse(root, skip)
        index = {v: i for i, v in enumerate(order)}
        parent = {root: root}

        def common(x, y):
            while x != y:
                if index[x] > index[y]:
                    x = parent[x]
                else:
                    y = parent[y]
            return x

        # Fixed point of the immediate dominator equations.
        changed = True
        while changed:
            changed = False
            for v in order[1:]:
                preds = iter(x for x in self.parents[v] if x in parent)
                p = next(preds)
                for x in preds:
                    p = common(p, x)
                if parent.get(v) != p:
                    parent[v] = p
                    changed = True
        sizes = [0] * len(self.edges)
        for _, length, owners in self.spans:
            live = iter(x for x in owners if x in parent)
            first = next(live, None)
            if first is not None:
                for other in live:
                    first = common(first, other)
                sizes[first] += length
        for v in reversed(order[1:]):
            sizes[parent[v]] += sizes[v]
        return sizes



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=Path.cwd(), help="Restored KurikPort project")
    parser.add_argument("--input", type=Path, default=Path("proof-dependencies.jsonl"))
    parser.add_argument("--root", action="append", help="Repeat for the union of several targets")
    parser.add_argument("--assume", action="append", default=[], metavar="THEOREM",
                        help="Model a separately proved theorem, keeping type dependencies")
    parser.add_argument("--rank", type=int, default=0, metavar="N",
                        help="List N theorem bodies with the largest individual effect")
    parser.add_argument("--modules", type=Path, help="New file for per-module totals in TSV format")
    args = parser.parse_args()
    if args.rank < 0:
        parser.error("Expected a nonnegative rank count")
    graph = Graph(args.project, args.input)
    names = args.root or ["ScienceJournal.coverage"]
    roots = {graph.declaration(name) for name in names}
    root = graph.join(roots)
    skip = graph.cut(args.assume)
    reached = set(graph.traverse(root, skip))
    sizes = graph.by_module(reached)
    missing = sum(i in reached and not row[4] for i, row in enumerate(graph.rows))
    total = sum(sizes.values())
    print(f"{', '.join(names)}\t{total} estimated bytes\t{missing} names without ranges")
    if args.modules:
        with args.modules.open("x", encoding="utf-8") as out:
            for module in sorted(sizes, key=lambda m: (-sizes[m], m)):
                print(sizes[module], module, sep="\t", file=out)
    if args.rank:
        savings = graph.savings(root, skip)
        candidates = [(savings[node], graph.rows[i][2]) for i, node in graph.proofs.items()
                      if i not in roots and graph.rows[i][4] and savings[node]]
        print("bytes removed\ttheorem")
        for saved, name in sorted(candidates, reverse=True)[:args.rank]:
            print(saved, name, sep="\t")


if __name__ == "__main__":
    main()
