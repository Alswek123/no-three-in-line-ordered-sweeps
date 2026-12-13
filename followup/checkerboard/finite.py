"""Optional numerical sanity check. Neither convergence proof uses this script."""
from itertools import product
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog


def solve(n, colour):
    sites = [(i,j) for i,j in product(range(n), repeat=2) if (i+j)%2 == colour]
    labels = {}
    rows = []
    cols = []
    for col,(x,y) in enumerate(sites):
        for label in enumerate((x,y,x+y,x-y)):
            rows.append(labels.setdefault(label, len(labels)))
            cols.append(col)
    mat = coo_matrix((np.ones(len(rows)), (rows, cols))).tocsr()
    res = linprog(-np.ones(len(sites)), A_ub=mat, b_ub=2*np.ones(len(labels)),
                  bounds=(0, None), method='highs')
    if not res.success:
        raise ValueError(res.message)
    val = -res.fun
    if not ((n-3)*1.5768225933 - 1e-6 <= val <= (n+1)*1.5768233969 + 1e-6):
        raise ArithmeticError((n, colour, val))
    return val/n


if __name__ == '__main__':
    print('n  even-LP/n  odd-LP/n')
    for n in (4,5,6,7,8,9,10,15,16,31,32,63,64,95,96,127,128):
        print(n, *(f'{solve(n, c):.10f}' for c in (0,1)))
