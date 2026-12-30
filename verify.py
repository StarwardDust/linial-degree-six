"""Verify the 6-regular counterexamples. Python 3.10+, standard library.
Run without arguments, or use, for example,
python verify.py 15 21 --export examples
"""
from argparse import ArgumentParser
from collections import deque
from functools import cache
from itertools import combinations, product
from pathlib import Path


def require(test, message):
    if not test:
        raise ValueError(message)


def construct(m):
    require(m >= 3, "use m >= 3")
    adj = [set() for _ in range(37*m)]
    names, chosen = [], set()

    def edge(u, v):
        require(u != v and v not in adj[u], ("loop or duplicate", u, v))
        adj[u].add(v)
        adj[v].add(u)

    for i in range(m):
        base = 37*i

        def clique(vs):
            for u, v in combinations(vs, 2):
                edge(base+u, base+v)

        def complete(xs, ys):
            for u, v in product(xs, ys):
                edge(base+u, base+v)

        names += [f"{i}/{s}" for s in
                  ("a", "b", "s1", "s2", "s3", "s4", "x", "z1", "z2", "c1", "c2")]
        clique(range(6))
        complete([6], range(2, 6))
        edge(base+1, 37*((i+1) % m))
        clique([6, 7, 8])
        complete([7, 8], [9, 10])
        take = {2, 6, 7, 8}
        if i > 0:
            take.add(0)
        if i < m-1:
            take.add(1)
        for j, off in enumerate((11, 24)):
            names += [f"{i}/arm{j+1}/{s}" for s in
                      ("g1", "g2", "p", "q", "U1", "U2", "U3",
                       "V1", "V2", "V3", "W1", "W2", "W3")]
            G = [off, off+1]
            p, q = off+2, off+3
            U, V, W = [list(range(off+k, off+k+3)) for k in (4, 7, 10)]
            for group in (G, [p, q], U, V, W):
                clique(group)
            complete(G, [7+j, 9, 10, p, q])
            complete([p], U)
            complete([q], V)
            for h in range(3):
                complete([U[h]], [V[h]])
                for k in range(3):
                    if h != k:
                        complete([W[h]], [U[k], V[k]])
            take.update([off, p, q, U[0], U[1]])
        chosen.update(base+t for t in take)
    return adj, names, chosen


def explore(adj, allowed, sources):
    reached = set(sources) & allowed
    queue, tree = deque(sorted(reached)), set()
    while queue:
        i = queue.popleft()
        for j in sorted(adj[i]):
            if j in allowed and j not in reached:
                reached.add(j)
                tree.add((min(i, j), max(i, j)))
                queue.append(j)
    return reached, tree


def check_tip(adj):
    # Free connected exterior. Each selected component must reach p or q.
    # Only the nine deeper vertices need coverage in this relaxation.
    ports, deep = {13, 14}, set(range(15, 24))
    tip = deep | ports
    require({v for v in tip if adj[v]-tip} == ports, "tip boundary")
    counts = []
    for size in range(5):
        valid = 0
        for sub in combinations(sorted(tip), size):
            S = set(sub)
            if deep <= S.union(*(adj[x] for x in S)) and explore(adj, S, ports)[0] == S:
                valid += 1
        counts.append(valid)
    require(counts[:4] == [0]*4 and counts[4] > 0, counts)
    print("Feasible tip subsets of sizes 0..4:", counts)


def check_root(adj):
    # Independent optimization on the 31 vertices, starting with x.
    vertices = set(range(6, 37))
    require({v for v in vertices if adj[v]-vertices} == {6}, "root boundary")
    closed = [sum(1 << (v-6) for v in (adj[i] | {i}) & vertices)
              for i in sorted(vertices)]
    full = (1 << 31)-1

    @cache
    def cost(mask):
        if mask == full:
            return 0
        # A selected vertex cannot grow the covered set again.
        # A step with no growth cannot unlock a new vertex.
        return 1 + min(cost(mask | row) for i, row in enumerate(closed)
                       if (mask >> i) & 1 and row & ~mask)

    optimum = 1 + cost(closed[0])
    require(optimum == 13, optimum)
    print("Rooted connected domination:", optimum, "DP states:", cost.cache_info().currsize)


def check(m, export=None, local=False):
    adj, names, S = construct(m)
    n = 37*m
    graph = {(i, j) for i, row in enumerate(adj) for j in row if i < j}
    require(len(names) == len(set(names)) == n, "labels")
    require(all(v not in row and len(row) == 6 for v, row in enumerate(adj)), "degree")
    require(all(i in adj[j] for i, row in enumerate(adj) for j in row), "symmetry")
    require(len(graph) == 3*n, "edge count")
    require(len(explore(adj, set(range(n)), {0})[0]) == n, "disconnected graph")
    if local:
        check_tip(adj)
        check_root(adj)
    between = {(u, v) for u, v in graph if u//37 != v//37}
    require(len(between) == m and len(set().union(*between)) == 2*m, "port incidence")
    require(sum(u in S and v in S for u, v in between) == m-1, "cycle witness")
    require(len(S) == 16*m-2, "CDS size")
    seen, tree = explore(adj, S, {min(S)})
    require(seen == S, "disconnected witness")
    for v in set(range(n)) - S:
        require(adj[v] & S, ("undominated", v))
        u = min(adj[v] & S)
        tree.add((min(u, v), max(u, v)))
    require(tree <= graph and len(tree) == n-1, "tree edges")
    T = [set() for _ in range(n)]
    for a, b in tree:
        T[a].add(b)
        T[b].add(a)
    require(len(explore(T, set(range(n)), {0})[0]) == n, "disconnected tree")
    require({v for v in range(n) if len(T[v]) > 1} == S, "internal vertices")
    leaves = sum(len(row) == 1 for row in T)
    require(leaves == 21*m+2 and 4*n-7*leaves == m-14, "leaf arithmetic")
    print(f"m={m}: n={n}, edges={len(graph)}, CDS={len(S)}, tree={len(tree)}, "
          f"leaves={leaves}, 4n-7L={4*n-7*leaves}")
    if export is not None:
        folder = export / f"m{m}"
        folder.mkdir(parents=True, exist_ok=True)
        for label, pairs in [("graph", graph), ("tree", tree)]:
            path = folder / (label + ".edges")
            path.write_text("".join(f"{u} {v}\n" for u, v in sorted(pairs)), encoding="ascii")
            readback = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
            require(readback == sorted(pairs), "edge file mismatch")
        (folder / "vertices.tsv").write_text("id\tblock_and_role\tin_CDS\n" +
            "".join(f"{i}\t{label}\t{int(i in S)}\n" for i, label in enumerate(names)),
            encoding="ascii")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", nargs="*", type=int)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    for k, size in enumerate(args.m or [3, 4, 14, 15, 21, 100]):
        check(size, args.export, k == 0)
    print("All checks passed.")
