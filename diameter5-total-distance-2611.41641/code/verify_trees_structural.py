"""Independent verification of max W over diameter-5 trees using structural enumeration
(central edge uv with two height-2 rooted trees), plus n=12 C11-duplication check."""

from collections import deque


def partitions(total: int, max_part: int | None = None):
    """Generate all integer partitions of `total` in non-increasing order."""
    if max_part is None:
        max_part = total
    if total == 0:
        yield ()
        return
    for first in range(min(total, max_part), 0, -1):
        for rest in partitions(total - first, first):
            yield (first,) + rest


def height2_rooted_trees(order: int):
    """All non-isomorphic rooted trees of given order and height exactly 2.
    Represented by tuple of child-counts (a_1, ..., a_k) in non-increasing order, a_1 >= 1.
    """
    if order < 3:
        return
    for p in partitions(order - 1):
        if p[0] >= 2:  # at least one child of root has >= 1 leaf
            yield tuple(x - 1 for x in p)


def wiener_and_diam_from_params(tu: tuple[int, ...], tv: tuple[int, ...]) -> tuple[int, int]:
    """Build the tree from (tu, tv) joined by central edge (0, 1) and compute diam, W via BFS."""
    edges = [(0, 1)]
    nxt = 2
    for root, children_leaves in ((0, tu), (1, tv)):
        for leaf_cnt in children_leaves:
            c = nxt
            nxt += 1
            edges.append((root, c))
            for _ in range(leaf_cnt):
                edges.append((c, nxt))
                nxt += 1
    n = nxt
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    diam = 0
    total_dist = 0
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = dist[u] + 1
                    q.append(w)
        for t in range(s + 1, n):
            d = dist[t]
            if d > diam:
                diam = d
            total_dist += d
    return diam, total_dist


def max_wiener_diam5_trees(n: int):
    """Enumerate all non-isomorphic trees on n vertices with diameter exactly 5."""
    count = 0
    best_w = -1
    best_trees = []
    for nu in range(3, n // 2 + 1):
        nv = n - nu
        if nv < 3:
            continue
        tus = list(height2_rooted_trees(nu))
        tvs = tus if nu == nv else list(height2_rooted_trees(nv))
        for i, tu in enumerate(tus):
            start_j = i if nu == nv else 0
            for tv in tvs[start_j:]:
                diam, w = wiener_and_diam_from_params(tu, tv)
                assert diam == 5, f"Expected diam 5, got {diam} for {tu}, {tv}"
                count += 1
                if w > best_w:
                    best_w = w
                    best_trees = [(tu, tv)]
                elif w == best_w:
                    best_trees.append((tu, tv))
    return count, best_w, best_trees


def cycle_duplicated_vertex(k: int, adjacent: bool):
    """C_k with one vertex duplicated (false twin if adjacent=False, true twin if adjacent=True)."""
    n = k + 1
    adj = [set() for _ in range(n)]
    for i in range(k):
        j = (i + 1) % k
        adj[i].add(j)
        adj[j].add(i)
    # Duplicate vertex 0 as vertex k
    for nb in list(adj[0]):
        adj[k].add(nb)
        adj[nb].add(k)
    if adjacent:
        adj[0].add(k)
        adj[k].add(0)

    diam = 0
    total_dist = 0
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = dist[u] + 1
                    q.append(w)
        for t in range(s + 1, n):
            d = dist[t]
            if d > diam:
                diam = d
            total_dist += d
    return diam, total_dist


def main():
    for n in range(12, 17):
        cnt, best_w, best_trees = max_wiener_diam5_trees(n)
        print(f"n={n}: count={cnt}, max_W={best_w}, extremal={best_trees}")

    d_false, w_false = cycle_duplicated_vertex(11, adjacent=False)
    d_true, w_true = cycle_duplicated_vertex(11, adjacent=True)
    print(f"C11 + false twin (n=12): diam={d_false}, W={w_false}")
    print(f"C11 + true twin  (n=12): diam={d_true}, W={w_true}")


if __name__ == "__main__":
    main()
