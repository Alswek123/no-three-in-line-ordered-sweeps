"""Optional floating-point search. The proof only uses the integer witness."""
import sys
from pathlib import Path

from verify import parameters


def fit(n, all_slopes):
    """Search on cell orbits. Extra normals are a heuristic subset for all_slopes."""
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix, vstack

    m = 2*n
    k = n*(n+1)//2
    x, y = np.indices((m, m)).reshape(2, -1)
    a, b = abs(2*x+1-m)//2, abs(2*y+1-m)//2
    u = np.maximum(a, b)
    ids = u*(u+1)//2 + np.minimum(a, b)
    objective = np.bincount(ids)/float(m*m)
    mats = []
    rhs = []
    directions = [(1,0), (1,1)]
    if all_slopes:
        directions.extend([(2,1), (3,1)])
    for i, j in directions:
        hist = coo_matrix((np.ones(len(ids)), (i*x+j*y, ids)),
                          shape=((i+j)*m+1, k)).tocsr()
        if j == 0:
            mat = hist[n:m]/m
        else:
            mat = sum(min(t, i+j-t, j)*hist[(i+j)*n-t:(i+j)*m-t]
                      for t in range(1, i+j))/(i*j*m)
        mats.append(mat)
        rhs.extend([1+((i+j)%2)]*mat.shape[0])
    result = linprog(-objective, A_ub=vstack(mats), b_ub=rhs,
                     bounds=(0, 24 if all_slopes else 10000), method='highs-ipm',
                     options={'primal_feasibility_tolerance': 1e-9,
                              'dual_feasibility_tolerance': 1e-9,
                              'ipm_optimality_tolerance': 1e-10})
    if not result.success:
        raise ArithmeticError(result.message)
    return result.x


def main():
    import numpy as np
    n = int(sys.argv[1])
    all_slopes = '--all' in sys.argv
    x = fit(n, all_slopes)
    scale = 10**10
    entries = {int(i): int(x[i] * scale) for i in np.flatnonzero(x >= 1 / scale)}
    m = 2*n
    rows, diag, total = parameters(n, entries)
    den = max(scale, (rows + 2*m-1)//(2*m), (diag + m-1)//m)
    out = Path(('full' if all_slopes else 'candidate') + f'{n}.txt')
    out.write_bytes((f'{n} {den}\n' +
                     ''.join(f'{i} {w}\n' for i, w in entries.items())).encode())
    print(out, total, m*m*den, total/(m*m*den), flush=True)


if __name__ == '__main__':
    main()
