"""Exhaustive check of all flag 2-complexes without boundary on n <= 6 vertices.

Verifies whether n = 7 (e.g. suspension of C_5) is minimal among flag
2-complexes without boundary (both strictly pure as defined in the paper,
and also checking if any non-pure 2-complexes satisfy the non-maximal condition).
"""

from __future__ import annotations

import itertools


def canonical_graph_key(n: int, edges: list[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
    """Return canonical edge-list tuple up to vertex permutation (n <= 6)."""
    edge_set = set(edges)
    best: tuple[tuple[int, int], ...] | None = None
    for perm in itertools.permutations(range(n)):
        relabeled = tuple(
            sorted(
                (min(perm[u], perm[v]), max(perm[u], perm[v]))
                for u, v in edge_set
            )
        )
        if best is None or relabeled < best:
            best = relabeled
    assert best is not None
    return best


def analyze_graphs_up_to_6() -> None:
    for n in range(1, 7):
        all_pairs = list(itertools.combinations(range(n), 2))
        m = len(all_pairs)
        pure_no_boundary: dict[tuple[tuple[int, int], ...], dict[str, object]] = {}
        non_pure_no_boundary: dict[tuple[tuple[int, int], ...], dict[str, object]] = {}

        for mask in range(1 << m):
            edges = [all_pairs[i] for i in range(m) if (mask >> i) & 1]
            adj = [0] * n
            for u, v in edges:
                adj[u] |= 1 << v
                adj[v] |= 1 << u

            # Quick prune for pure 2-complex without boundary:
            # Every vertex in a pure 2-complex without boundary must have deg >= 4
            # (or be absent? No, n vertices means V(C) = [n], or wait: if isolated vertices exist,
            # they're maximal 0-faces, breaking purity of dim 2!).
            # To also check non-pure 2-complexes, we compute all cliques directly.
            faces: list[int] = [0]  # bitmasks of vertices
            # Size 1
            for v in range(n):
                faces.append(1 << v)
            # Size 2..n
            cur_level = [1 << v for v in range(n)]
            max_clique_size = 1
            for k in range(2, n + 1):
                next_level: list[int] = []
                seen = set()
                for f_mask in cur_level:
                    # Common neighbors of all vertices in f_mask with index > max(f_mask)
                    common = (1 << n) - 1
                    tmp = f_mask
                    max_v = -1
                    while tmp:
                        lsb = tmp & -tmp
                        v = lsb.bit_length() - 1
                        if v > max_v:
                            max_v = v
                        common &= adj[v]
                        tmp ^= lsb
                    # Only add vertices > max_v to avoid duplicates
                    common &= ~((1 << (max_v + 1)) - 1)
                    while common:
                        lsb = common & -common
                        nf = f_mask | lsb
                        if nf not in seen:
                            seen.add(nf)
                            next_level.append(nf)
                        common ^= lsb
                if not next_level:
                    break
                max_clique_size = k
                faces.extend(next_level)
                cur_level = next_level

            if max_clique_size != 3:
                continue  # dimension must be 2

            # Find facets (inclusion-maximal faces)
            facets = [
                f for f in faces if not any((f != g) and ((f & g) == f) for g in faces)
            ]
            facet_dims = {f.bit_count() - 1 for f in facets}
            is_pure = facet_dims == {2}

            # Check: every non-maximal face is contained in >= 2 facets
            facet_set = set(facets)
            non_max = [f for f in faces if f not in facet_set]
            ok_no_boundary = all(
                sum(1 for fac in facets if (f & fac) == f) >= 2 for f in non_max
            )

            if not ok_no_boundary:
                continue

            key = canonical_graph_key(n, edges)
            info = {
                "num_edges": len(edges),
                "num_facets": len(facets),
                "facet_dims": sorted(facet_dims),
                "deg_seq": sorted(adj[v].bit_count() for v in range(n)),
            }
            if is_pure:
                if key not in pure_no_boundary:
                    pure_no_boundary[key] = info
            else:
                if key not in non_pure_no_boundary:
                    non_pure_no_boundary[key] = info

        print(
            f"n={n}: pure flag 2-complexes without boundary = {len(pure_no_boundary)}, "
            f"non-pure (dim=2, non-max in >=2 facets) = {len(non_pure_no_boundary)}"
        )
        for key, info in pure_no_boundary.items():
            print(f"  [PURE] edges={key}, info={info}")
        for key, info in non_pure_no_boundary.items():
            print(f"  [NON-PURE] edges={key}, info={info}")


if __name__ == "__main__":
    analyze_graphs_up_to_6()
