"""Numerical checks for the k-polygon result. Requires numpy and scipy. Run: python checks.py"""
import itertools
import numpy as np
from scipy.optimize import linprog


def polygon(n):
    t = 1 / np.cos(np.pi / n); r = np.sqrt(t)
    V = np.array([[1, r * np.cos(2 * np.pi * i / n), r * np.sin(2 * np.pi * i / n)] for i in range(n)])
    E = []
    for i in range(n):
        e = np.cross(V[i], V[(i + 1) % n]); e = e if e @ V[(i + 2) % n] > 0 else -e
        E.append(e / e[0])
    return V, np.array(E), np.array([1, 2 / t, 2 / t]), t


def kron(vs):
    f = vs[0]
    for v in vs[1:]:
        f = np.kron(f, v)
    return f


def local_ascent(ns, weights, starts, seed=1):
    """Maximise the weighted squared norm over X_k by repeated LPs (a heuristic lower bound on the max)."""
    rng = np.random.default_rng(seed); P = [polygon(n) for n in ns]
    A = np.array([-kron(es) for es in itertools.product(*[p[1] for p in P])]); dim = 3 ** len(ns)
    Aeq = np.zeros((1, dim)); Aeq[0, 0] = 1; best = 0
    for _ in range(starts):
        c = rng.normal(size=dim)
        for _ in range(80):
            x = linprog(-c, A_ub=A, b_ub=np.zeros(len(A)), A_eq=Aeq, b_eq=[1],
                        bounds=[(None, None)] * dim, method="highs").x
            c2 = weights * x
            if np.allclose(c2 / np.linalg.norm(c2), c / np.linalg.norm(c), atol=1e-10):
                break
            c = c2
        best = max(best, x @ (weights * x))
    return best


if __name__ == "__main__":
    # 1. Three decagons: exact counterexample to the weighted bound 27.
    V, E, Hn, t = polygon(10); r = np.sqrt(t)
    M = np.zeros((3, 3, 3)); M[0, 0, 0] = 1; M[1, 1, 1] = 1 / r
    M[1, 2, 2] = M[2, 1, 2] = M[2, 2, 1] = -1 / r
    print("min effect value:", min(kron(es) @ M.ravel() for es in itertools.product(E, E, E)))
    print("weighted norm:", M.ravel() @ (kron([Hn] * 3) * M.ravel()), " 16+5*sqrt(5) =", 16 + 5 * np.sqrt(5))
    # 2. Euclidean bound: heuristic maximum equals prod(1+t).
    for ns in [(4, 4, 4), (10, 10, 10), (4, 5, 6), (12, 13, 14)]:
        print(ns, "max |M|^2 ~", round(local_ascent(ns, np.ones(27), 40), 6),
              " bound:", round(float(np.prod([1 + polygon(n)[3] for n in ns])), 6))
