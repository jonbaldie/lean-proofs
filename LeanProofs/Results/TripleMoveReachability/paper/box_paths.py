"""Exact certificates and signed unit schedules. Vertices are numbered 0,...,n-1."""
from collections import deque
from fractions import Fraction
from heapq import heappop, heappush


def common_order(neighbors, active, lower, upper):
    """Return a common order, or None: the all-ones witness then has no geodesic.

    neighbors is a sequence of neighbor sets; lower and upper are padding vectors,
    not box limits. Reject inputs outside the theorem instead of answering False.
    """
    n = len(neighbors)
    vertices = set(range(n))
    active = set(active)
    if not active <= vertices or len(lower) != n or len(upper) != n:
        raise ValueError('bad vertex set or padding dimension')
    for v, adj in enumerate(neighbors):
        if (v in adj or not adj <= vertices or
                any(v not in neighbors[w] for w in adj)):
            raise ValueError('expected simple undirected adjacency sets')
        minimum = max(0, len(adj)-1) if v in active else len(active & adj)//2
        if any(type(b) is not int or b < minimum for b in (lower[v], upper[v])):
            raise ValueError('padding outside the degree-minus-one regime')
    reached = vertices - active
    queue = deque(reached)
    while queue:
        new = neighbors[queue.popleft()] - reached
        reached.update(new)
        queue.extend(new)
    if reached != vertices:
        raise ValueError('ungrounded active component')

    s, t = n, n+1
    graph = {v: neighbors[v] & active for v in active}
    graph[s], graph[t] = {t}, {s}
    for v in active:
        for pole, pad in ((s, lower[v]), (t, upper[v])):
            if neighbors[v] - active or pad >= len(neighbors[v]):
                graph[v].add(pole)
                graph[pole].add(v)

    order = [s, t]
    outside = set(active)
    while outside:
        # Insert a path with distinct old ends and new internal vertices.
        start = next((v for v in sorted(outside) if graph[v] - outside), None)
        if start is None:
            return None
        left = min(graph[start] - outside)
        parent = {start: None}
        queue = deque([start])
        while queue:
            v = queue.popleft()
            ends = graph[v] - outside - {left}
            if ends:
                right = min(ends)
                break
            for w in sorted(graph[v] & outside):
                if w not in parent:
                    parent[w] = v
                    queue.append(w)
        else:
            return None
        path = []
        while v is not None:
            path.append(v)
            v = parent[v]
        i, j = order.index(left), order.index(right)
        if i < j:
            path.reverse()
        pos = min(i, j) + 1
        order[pos:pos] = path
        outside.difference_update(path)
    return order[1:-1]


def recover_script(neighbors, order, x, y):
    """Recover the unique integer script, or None if incompatible.

    Use a certificate from common_order for this graph. The passive equations
    must still be checked after solving the active principal system.
    """
    n, m = len(neighbors), len(order)
    if len(x) != n or len(y) != n or any(type(a) is not int for row in (x, y) for a in row):
        raise ValueError('expected integer endpoints on the vertex set')
    matrix = [[Fraction(-len(neighbors[v]) if w == v else int(w in neighbors[v]))
               for w in order] + [Fraction(y[v]-x[v])] for v in order]
    for j in range(m):
        # The principal block of -F is positive definite, so no pivot is zero.
        pivot = matrix[j][j]
        matrix[j] = [a/pivot for a in matrix[j]]
        for i, row in enumerate(matrix):
            if i != j and row[j]:
                matrix[i] = [a-row[j]*b for a, b in zip(row, matrix[j])]
    c = [0]*n
    for v, row in zip(order, matrix):
        if row[-1].denominator != 1:
            return None
        c[v] = int(row[-1])
    if any(y[v]-x[v] != sum(c[w]-c[v] for w in ns) for v, ns in enumerate(neighbors)):
        return None
    return c


def schedule(order, script):
    """Yield (exact time, vertex, sign) in geodesic order for the given certificate."""
    if (any(type(c) is not int for c in script) or len(set(order)) != len(order)
            or not set(order) <= set(range(len(script)))
            or any(script[v] for v in set(range(len(script))) - set(order))):
        raise ValueError('expected an integer script supported on the ordered sites')
    heap = []
    for rank, v in enumerate(order):
        c = script[v]
        if c:
            priority = (c > 0, -c, rank if c > 0 else -rank, v)
            heappush(heap, (Fraction(1, 2*abs(c)), priority, 1))
    while heap:
        time, priority, j = heappop(heap)
        v = priority[-1]
        c = script[v]
        yield time, v, 1 if c > 0 else -1
        if j < abs(c):
            heappush(heap, (Fraction(2*j+1, 2*abs(c)), priority, j+1))
